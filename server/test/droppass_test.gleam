import gleam/list
import gleam/option.{Some}
import open_loop/storage/port
import open_loop/storage/s3
import v4_leases_test
import v4_test

pub fn main() {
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
