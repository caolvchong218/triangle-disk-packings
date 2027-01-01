# Version 1 · Six and seven equilateral triangles

The English working draft is titled **Linear stability for six and seven equilateral triangles in a disk**. It gives an analytic argument for the two minimum radii, uniqueness and linear stability with a matching lower example. The exponent is sharp. No optimality claim is made for the numerical stability constant. OpenAI Codex generated the argument and the draft. External mathematical review and human approval are pending.

## Record of the public versions

The times below are UTC, taken from [GitHub repository activity](https://api.github.com/repos/caolvchong218/triangle-disk-packings/activity?per_page=100). They identify server events on the main branch. The local Git commit time can differ. The accompanying JSON preserves the event IDs and full revision identifiers.

| Time on 1 January 2027 (UTC) | First version in this repository with the listed material |
|---|---|
| 14:38:54 | [Minimum radii for three and four in Lean](https://github.com/caolvchong218/triangle-disk-packings/tree/e4c522e8d8926483bae52f18626beb36d3e2bc85) |
| 14:48:16 | [Explicit geometric formulations](https://github.com/caolvchong218/triangle-disk-packings/tree/05e1172b4d8f8bbe3205039a93d1cfb9c5b15007) |
| 15:27:55 | [Uniqueness for three and four in Lean](https://github.com/caolvchong218/triangle-disk-packings/tree/6d702f213598d094d5a47d4843cff0bc623dde7f) |
| 16:15:41 | [Seven, geometric proof of optimality and uniqueness](https://github.com/caolvchong218/triangle-disk-packings/blob/4e082b93cd9ccdc9e49c324ae971182cb4b91a60/docs/seven.md) |
| 16:51:24 | [Eight, computer-assisted proof draft](https://github.com/caolvchong218/triangle-disk-packings/tree/3811e34a0deeb3fb571c5451f5a6fc7db9c31024/papers/eight) |
| 17:06:48 | [Six and seven, linear stability manuscript](https://github.com/caolvchong218/triangle-disk-packings/tree/8c9e0db5f0f032c548cf4375dc22d98f5195acea/papers/regular) |

Friedman's [catalog](https://erich-friedman.github.io/packing/triincir/) records the earlier constructions. The dates in this table concern the proof files in this project. They cannot establish priority over independent work.

## Independent timestamp

Download **regular-v1-evidence.zip** from the [v1 release](https://github.com/caolvchong218/triangle-disk-packings/releases/tag/regular-v1) and extract it. The FreeTSA RFC 3161 response was issued on **2027-01-01 at 17:09:05.869 UTC**. Its serial number is `0x0B507F27`. It covers the exact bytes of the SHA-256 manifest, whose digest is

```text
28f1cdba0b3b725248b853f733ae221e92143cfd40dd23933ee24919ea9ed3bb
```

The four entries are the English PDF, its LaTeX source, a fixed Git archive of the entire repository at commit `8c9e0db5f0f032c548cf4375dc22d98f5195acea` and selected fields of the GitHub activity log. The Chinese translation, this guide, verification helper and release description were prepared later. Use the enclosed `proofs-v1.zip` when checking bytes. GitHub's automatic source archives can use different compression or prefixes.

The SHA-256 digest of the complete download, including the helper files, is `57805c8f25b522d0d5cc92f9dbeb3961a85f1a74b6553224b39d20e9747c6d46`.

## Verification

First check the public [FreeTSA root certificate and fingerprint](https://freetsa.org/index_en.php) against an independently obtained copy. The SHA-256 of the original PEM file is `2151b61137ffa86bf664691ba67e7da0b19f98c758e3d228d5d8ebf27e044438`. The trust decision belongs to the verifier. No system-wide certificate installation is required.

From the extracted folder run `python -ISB verify.py` using Python 3 and OpenSSL. A full path to a preferred OpenSSL executable can be supplied as the first argument. Alternatively, these are the individual commands on a system with sha256sum and OpenSSL.

```sh
sha256sum -c SHA256SUMS
openssl ts -verify -in manifest.tsr -queryfile manifest.tsq -CAfile cacert.pem
openssl ts -verify -in manifest.tsr -data SHA256SUMS -CAfile cacert.pem
openssl ts -reply -in manifest.tsr -text
```

The response includes the signing certificate. The contemporaneous certificate revocation list and a separate copy of the signing certificate are also enclosed. Keep all files byte-for-byte unchanged, including line endings. For long-term validation retain the original package and check the certificate chain and revocation status at the signing time.

A valid response under the chosen trust root gives evidence that the manifest digest existed by the timestamp. GitHub event times come from the host. The activity extract was assembled locally and is not a separately signed GitHub attestation. Neither source establishes the identity of a mathematical author, correctness, priority, or peer review.
