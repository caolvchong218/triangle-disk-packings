# Eight equilateral triangles · version 1

**[Optimal packing of eight equilateral triangles in a disk](https://github.com/caolvchong218/triangle-disk-packings/releases/download/eight-v1/eight.pdf)** · [中文论文](https://github.com/caolvchong218/triangle-disk-packings/releases/download/eight-v1/eight-zh.pdf) · [Release](https://github.com/caolvchong218/triangle-disk-packings/releases/tag/eight-v1) · **[Download the evidence package](https://github.com/caolvchong218/triangle-disk-packings/releases/download/eight-v1/eight-v1-evidence.zip)**

This working paper gives a computer-assisted proof of optimality and uniqueness for eight independently oriented unit equilateral triangles in a disk. [Erich Friedman’s catalog](https://erich-friedman.github.io/packing/triincir/) credits the configuration to Maurizio Morandi in April 2008. OpenAI Codex generated the proof, programs and text. There is no claim of priority, human endorsement, external peer review or Lean verification.

## Publication history

| Material | UTC on 1 January 2027 | Beijing time on 2 January 2027 |
|---|---|---|
| [First public proof notes and programs in this repository](https://github.com/caolvchong218/triangle-disk-packings/tree/3811e34a0deeb3fb571c5451f5a6fc7db9c31024/papers/eight) | 16:51:24 | 00:51:24 |
| [Standalone English and Chinese papers](https://github.com/caolvchong218/triangle-disk-packings/tree/4156ad3ffa778bdf958d7590ec96cc41845bd2a0/papers/eight/article) | 17:26:40 | 01:26:40 |
| FreeTSA RFC 3161 response | 17:27:12.586 | 01:27:12.586 |

The first two entries are push events on the main branch from the [GitHub repository activity API](https://api.github.com/repos/caolvchong218/triangle-disk-packings/activity?per_page=100). The selected fields in `github-activity.json` include event IDs and full commit IDs. This extract was assembled locally. It has no separate GitHub signature.

## Independent timestamp

The [FreeTSA](https://freetsa.org/index_en.php) response has serial number `0x0B509052`. The SHA-256 digest of the timestamped manifest `SHA256SUMS` is

~~~text
db8ee69a4c333d87dc0a5aade2e14241fdce4e77d76306e42d18ccef4a02265d
~~~

The six entries are the English and Chinese PDFs, both LaTeX sources, `eight-proofs-v1.zip` and `github-activity.json`. The proof archive contains the 24 tracked files under `papers/eight` at commit `4156ad3ffa778bdf958d7590ec96cc41845bd2a0`. These include the original proof notes, code and recorded output alongside the new article. The programs and reference output match commit `3811e34` byte for byte.

Use the exact release files. Automatic GitHub source archives may have a different directory structure or compression. The verification script, this guide and the outer evidence ZIP were assembled after the timestamp. They are outside the six-entry manifest.

The SHA-256 digest of the complete download, including the helper files, is `63cc37468b2446ac42c50a0f5f0ca16c85c637e6256e8de74201a4b185221302`.

## Verification

Extract **eight-v1-evidence.zip** and enter the resulting folder. Compare the included root certificate with an independent copy from [FreeTSA](https://freetsa.org/index_en.php). The SHA-256 of the original PEM file is `2151b61137ffa86bf664691ba67e7da0b19f98c758e3d228d5d8ebf27e044438`. No system-wide certificate installation is needed.

Run `python -ISB verify.py` with Python 3 and OpenSSL. This checks all six file hashes, matches the four manuscript files to the proof archive and verifies the signed response against both the original request and the manifest. To select another OpenSSL executable, supply its full path as the first argument. For manual verification use the following commands.

~~~sh
sha256sum -c SHA256SUMS
openssl ts -verify -in manifest.tsr -queryfile manifest.tsq -CAfile cacert.pem
openssl ts -verify -in manifest.tsr -data SHA256SUMS -CAfile cacert.pem
openssl ts -reply -in manifest.tsr -text
~~~

To reproduce the arithmetic results, extract `eight-proofs-v1.zip`, enter `eight-v1` and run `python -ISB papers/eight/run_checks.py` with Python 3.10 or later. Compare the output with `papers/eight/checks.txt`. The geometric proof requires separate mathematical review.

The signed response includes the signing certificate. A separate copy and a contemporaneous certificate revocation list are provided for archival use. Preserve the files byte for byte, including line endings. For long-term validation check the chain and revocation status at the signing time under the chosen trust policy.

A valid response under the accepted trust root provides evidence that the manifest digest existed by the stated time. It cannot establish authorship, discovery date, mathematical correctness or priority.

## 中文说明

八块的分步证明与程序于北京时间 2027 年 1 月 2 日 00:51:24 在本仓库公开。中英文独立论文于 01:26:40 公开。本次时间戳的签发时间为 01:27:12.586，覆盖两份 PDF、两份 LaTeX 源码、包含原证明和复算程序的快照，以及 GitHub 活动记录摘录的哈希清单。

下载并解压完整存证包，核对 FreeTSA 根证书后，在解压目录运行 `python -ISB verify.py`。如要复算数学部分，再解压包内的 `eight-proofs-v1.zip`，进入 `eight-v1` 目录，运行 `python -ISB papers/eight/run_checks.py`。数学证明仍待人工审阅和外部同行评审。时间戳只能用于核验文件的时间和内容，不能单独证明作者身份或首证优先权。
