use flate2::{Compression, read::GzDecoder, write::GzEncoder};
use std::fs::File;
use std::io::{BufReader, BufWriter, Write, copy};

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let from = File::open(&args[2])?;
    let to = BufWriter::new(File::create(&args[3])?);
    let (read, written);
    if args[1] == "unpack" {
        read = from.metadata()?.len();
        let mut to = to;
        written = copy(&mut GzDecoder::new(BufReader::new(from)), &mut to)?;
        to.flush()?;
    } else {
        let mut packer = GzEncoder::new(to, Compression::default());
        read = copy(&mut BufReader::new(from), &mut packer)?;
        packer.finish()?.flush()?;
        written = std::fs::metadata(&args[3])?.len();
    }
    println!("{read} -> {written}");
    Ok(())
}
