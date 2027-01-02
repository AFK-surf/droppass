import droppass/sync_events
import gleam/erlang/process
import gleam/list
import gleam/option.{Some}
import gleam/otp/actor
import open_loop/storage/port
import open_loop/storage/s3
import redis_resp
import v4_leases_test
import v4_test

pub fn main() {
  redis_notifications()
  s3_listing()
  v4_leases_test.run()
  v4_test.run()
}

fn s3_listing() {
  let start = "<ListBucketResult>"
  let end = "</ListBucketResult>"
  let more = "<IsTruncated>true</IsTruncated>"
  let last = "<IsTruncated>false</IsTruncated>"
  let assert Ok(#(page, True)) =
    s3.parse_list(
      start
      <> more
      <> "<EncodingType>url</EncodingType>"
      <> "<CommonPrefixes><Prefix>a%2Fb%2F</Prefix></CommonPrefixes>"
      <> "<NextContinuationToken>a&amp;b</NextContinuationToken>"
      <> end,
    )
  let assert ["a%2Fb%2F"] = page.prefixes
  let assert Some("a&b") = page.next_token
  let assert Ok(#(_, False)) = s3.parse_list(start <> last <> end)
  list.each(
    [
      start <> end,
      start <> last,
      start <> more <> end,
      start <> "<IsTruncated>unknown</IsTruncated>" <> end,
      start <> last <> "<CommonPrefixes></CommonPrefixes>" <> end,
    ],
    fn(xml) {
      let assert Error(port.IoError(_)) = s3.parse_list(xml)
      Nil
    },
  )
}

@external(erlang, "droppass_redis_test_ffi", "with_broker")
fn with_broker(conflict: fn(String) -> Nil, subscribe: fn(String) -> Nil) -> Nil

fn redis_notifications() {
  use url <- with_broker(fn(url) {
    let assert Ok(config) = sync_events.parse(url)
    let assert Error(actor.InitFailed("Redis client already registered")) =
      sync_events.redis_supervised(config).start()
    Nil
  })
  let assert Ok(config) = sync_events.parse(url)
  let assert Ok(started) = sync_events.redis_supervised(config).start()
  let events = process.new_subject()
  let assert Ok(Nil) =
    sync_events.subscribe(sync_events.Redis, "events", fn(text) {
      process.send(events, text)
    })
  let assert Ok("before") = process.receive(events, 5000)
  let assert Ok("disconnect") = process.receive(events, 5000)
  let assert Ok("after") = process.receive(events, 5000)
  redis_resp.stop(started.data)
}
