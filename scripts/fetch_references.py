#!/usr/bin/env python3
"""Download the mathematical references from their original hosts."""

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.error import URLError
from urllib.request import Request, urlopen
import sys


SOURCES = (
    ('02_Schwartz_2016_Phase_Transition.pdf',
     'https://arxiv.org/pdf/1610.03303v3',
     'a3b6b2ec103c9cfa286a0cd43e5d240c025615f84375a74f3a02d8cbc5a6c8d6'),
    ('TeX/02_Schwartz_2016_Phase_Transition.tar.gz',
     'https://arxiv.org/src/1610.03303v3',
     'ff0fa3ec7519c29cf8bd19b426e5473bcba04a315bffa1848c54201175ae2c80'),
    ('03_Tumanov_Biquadratic_Energy.pdf',
     'https://arxiv.org/pdf/1208.5044v2',
     '813d704820f06c2013856f123d52d4f6b848a50a444ff7d4d38b988e221a0f3d'),
    ('TeX/03_Tumanov_Biquadratic_Energy.tex',
     'https://arxiv.org/src/1208.5044v2',
     '37aaf64d3c4a2d86a08f5517b3f62b6e6b4295ff1f874ddc2e6e6c2cb850a95e'),
    ('04_Schwartz_Positive_Dominance_Algorithm.pdf',
     'https://www.math.brown.edu/reschwar/MathNotes/posdom.pdf',
     '6c4a5145c9992c8176a58f1d55eb418d4f864a2abbd82a056502e0d8814b1b59'),
    ('11_Schwartz_2010_Five_Electron_arXiv.pdf',
     'https://arxiv.org/pdf/1001.3702v5',
     '8e2118c1f2b4161a24fc442c493a8a282527f879cbdf91fc6e9d527be4afdafc'),
    ('TeX/11_Schwartz_2010_Five_Electron_arXiv.tar.gz',
     'https://arxiv.org/src/1001.3702v5',
     '1076f87fd3670ab5e9f9d56f468edf63150267673ac91dcaf90d39982b165870'),
    ('Schwartz_Companion_Code/Schwartz_2026_TBP.tar',
     'https://www.math.brown.edu/reschwar/Papers/TBP.tar',
     '7ca9d66d94b034e467ce5182d4a91df9e843d62ba1664bf70c2691f330785953'),
    ('Schwartz_2024/0_Main.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point0.pdf',
     '7b7a12674852d0169ee46b4dc2b97577282e92be931ce4862b2cb18cf87d81e1'),
    ('Schwartz_2024/1_Energy_Lemma.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point1.pdf',
     'd545d04f79e7d735d1a7958e11ecb491ddf6d6b2770495f215e822b61891ba90'),
    ('Schwartz_2024/2_Big_Calculation.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point2.pdf',
     'e160ee5671267d24a671843b4c006c37dbae0b34231aa763c5fefcbcb3afda10'),
    ('Schwartz_2024/3_Local_Analysis.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point3.pdf',
     '1470c88bfcf1f761abdacd3065e890ab5cee346f86cee2038ee0441027285afd'),
    ('Schwartz_2024/4_Interpolation.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point4.pdf',
     '70f6d7ee3cbed55c2fdaca0df465308f46f26d949f71e113866b99e2b647b46f'),
    ('Schwartz_2024/5_Symmetrization.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point5.pdf',
     'daecbad032d6ee0a5c21be17ea4b85f4a010990da14e8ddeb60b093c679ce315'),
    ('Schwartz_2024/6_Endgame.pdf',
     'https://www.math.brown.edu/reschwar/Papers/five_point6.pdf',
     'f3dccdf1eaed0c70e0ca1c4c04136c4842f600b79db28240bc226a7ba3ed8692'),

)


def download(target, url, checksum):
    if target.is_file() and sha256(target.read_bytes()).hexdigest() == checksum:
        print(f"Present: {target.name}")
        return
    if target.exists():
        raise ValueError("existing file differs from the recorded original")

    request = Request(url, headers={"User-Agent": "Schwartz-5PointEnergy reference downloader"})
    with urlopen(request, timeout=45) as response:
        contents = response.read()
    if target.suffix == ".tex" and contents.startswith(b"\x1f\x8b"):
        import gzip
        contents = gzip.decompress(contents)
    if sha256(contents).hexdigest() != checksum:
        raise ValueError("the source file differs from the edition recorded by the project")

    target.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=target.parent, delete=False) as temporary:
        pending = Path(temporary.name)
        temporary.write(contents)
    try:
        pending.replace(target)
    finally:
        pending.unlink(missing_ok=True)
    print(f"Downloaded: {target.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default_output = Path(__file__).resolve().parents[1] / "参考文献" / "原文下载"
    parser.add_argument("--output", type=Path, default=default_output, help="destination folder")
    args = parser.parse_args()

    errors = 0
    for relative_path, url, checksum in SOURCES:
        try:
            download(args.output / relative_path, url, checksum)
        except (OSError, URLError, ValueError) as error:
            print(f"{relative_path}: {error} ({url})", file=sys.stderr)
            errors += 1
    return int(errors > 0)


if __name__ == "__main__":
    sys.exit(main())
