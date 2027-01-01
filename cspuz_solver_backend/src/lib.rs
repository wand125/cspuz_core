#![allow(static_mut_refs)] // TODO: remove this

extern crate cspuz_rs;

pub mod board;
mod puzzle;
mod uniqueness;
mod numlin_json;
mod numlin_web;
pub mod cubes;
pub mod numlin_cube;
#[cfg(not(target_family = "wasm"))]
pub mod numlin_coop;
#[cfg(target_family = "wasm")]
#[allow(dead_code)] // Only the message driver is reachable in a Web Worker.
mod numlin_coop;

#[cfg(test)]
pub mod testing;

use board::Board;
use cspuz_rs::serializer::{get_kudamono_url_info_detailed, url_to_puzzle_kind};
pub use puzzle::{list_penpa_edit_puzzles, list_puzzles_for_enumerate, list_puzzles_for_solve};
pub use uniqueness::Uniqueness;

static mut SHARED_ARRAY: Vec<u8> = vec![];

fn parse_penpa_edit_special_url(url: &str) -> Option<(&str, &str)> {
    let separator = url.find("!")?;
    let kind = &url[..separator];
    let url = &url[separator + 1..];

    if !(url.starts_with("https://opt-pan.github.io/penpa-edit/")
        || url.starts_with("penpa-edit-predecoded:"))
    {
        return None;
    }

    Some((kind, url))
}

thread_local! {
    static SOLVE_VARIANT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The variant requested by the current [`decode_and_solve_variant`] call (0 otherwise).
pub(crate) fn solve_variant() -> usize {
    SOLVE_VARIANT.with(|v| v.get())
}

/// Solves with an alternative model or random seed.  Every variant gives the same result; they
/// differ only in speed, so that several can be run side by side (one per thread or Web Worker)
/// and the first result taken.  Variant 0 is `decode_and_solve`.  Puzzles without variants ignore it.
pub fn decode_and_solve_variant(url: &[u8], variant: usize) -> Result<Board, &'static str> {
    SOLVE_VARIANT.with(|v| v.set(variant));
    let result = decode_and_solve(url);
    SOLVE_VARIANT.with(|v| v.set(0));
    result
}

pub fn decode_and_solve(url: &[u8]) -> Result<Board, &'static str> {
    let url = std::str::from_utf8(url).map_err(|_| "failed to decode URL as UTF-8")?;

    if let Some(puzzle_kind) = url_to_puzzle_kind(url) {
        return puzzle::dispatch_puzz_link(&puzzle_kind, url).unwrap_or(Err("unknown puzzle type"));
    }

    if let Some(puzzle_info) = get_kudamono_url_info_detailed(url) {
        let puzzle_kind = *puzzle_info.get("G").unwrap_or(&"");
        let puzzle_variant = *puzzle_info.get("V").unwrap_or(&"");

        return puzzle::dispatch_kudamono(puzzle_kind, puzzle_variant, url)
            .unwrap_or(Err("unknown puzzle type"));
    }

    if let Some((kind, url)) = parse_penpa_edit_special_url(url) {
        return puzzle::dispatch_penpa_edit(kind, url).unwrap_or(Err("unknown puzzle type"));
    }

    Err("URL cannot be parsed")
}

fn decode_and_enumerate(
    url: &[u8],
    num_max_answers: usize,
) -> Result<(Board, Vec<Board>), &'static str> {
    let url = std::str::from_utf8(url).map_err(|_| "failed to decode URL as UTF-8")?;

    let puzzle_kind = url_to_puzzle_kind(url).ok_or("puzzle type not detected")?;

    puzzle::dispatch_puzz_link_enumerate(&puzzle_kind, url, num_max_answers)
        .unwrap_or(Err("unknown puzzle type"))
}

#[no_mangle]
fn solve_problem(url: *const u8, len: usize) -> *const u8 {
    solve_problem_variant(url, len, 0)
}

#[no_mangle]
fn solve_problem_variant(url: *const u8, len: usize, variant: usize) -> *const u8 {
    let url = unsafe { std::slice::from_raw_parts(url, len) };
    let result = decode_and_solve_variant(url, variant);

    let ret_string = match result {
        Ok(board) => {
            format!("{{\"status\":\"ok\",\"description\":{}}}", board.to_json())
        }
        Err(err) => {
            // TODO: escape `err` if necessary
            format!("{{\"status\":\"error\",\"description\":\"{}\"}}", err)
        }
    };

    let ret_len = ret_string.len();
    unsafe {
        SHARED_ARRAY.clear();
        SHARED_ARRAY.reserve(4 + ret_len);
        SHARED_ARRAY.push((ret_len & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 8) & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 16) & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 24) & 0xff) as u8);
        SHARED_ARRAY.extend_from_slice(ret_string.as_bytes());
        SHARED_ARRAY.as_ptr()
    }
}

#[no_mangle]
fn enumerate_answers_problem(url: *const u8, len: usize, num_max_answers: usize) -> *const u8 {
    let url = unsafe { std::slice::from_raw_parts(url, len) };
    let result = decode_and_enumerate(url, num_max_answers);

    let ret_string = match result {
        Ok((common, per_answer)) => {
            let uniqueness = match common.uniqueness {
                Uniqueness::Unique => ",\"isUnique\":true",
                Uniqueness::NonUnique => ",\"isUnique\":false",
                Uniqueness::NotApplicable | Uniqueness::NoAnswer => "",
            };
            format!(
                "{{\"status\":\"ok\",\"description\":{{\"common\":{},\"answers\":[{}]{}}}}}",
                common.to_json(),
                per_answer
                    .iter()
                    .map(|x| x.to_json())
                    .collect::<Vec<_>>()
                    .join(","),
                uniqueness
            )
        }
        Err(err) => {
            // TODO: escape `err` if necessary
            format!("{{\"status\":\"error\",\"description\":\"{}\"}}", err)
        }
    };

    let ret_len = ret_string.len();
    unsafe {
        SHARED_ARRAY.clear();
        SHARED_ARRAY.reserve(4 + ret_len);
        SHARED_ARRAY.push((ret_len & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 8) & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 16) & 0xff) as u8);
        SHARED_ARRAY.push(((ret_len >> 24) & 0xff) as u8);
        SHARED_ARRAY.extend_from_slice(ret_string.as_bytes());
        SHARED_ARRAY.as_ptr()
    }
}
