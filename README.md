# PQSM: Post-Quantum Sealed Messaging

This is the working area for the individual Internet-Draft, "PQSM: Post-Quantum Sealed Messaging".

* [Editor's Copy](https://isakruas.github.io/pqsm/#go.draft-ruas-cfrg-pqsm.html)
* [Datatracker Page](https://datatracker.ietf.org/doc/draft-ruas-cfrg-pqsm)
* [Individual Draft](https://datatracker.ietf.org/doc/html/draft-ruas-cfrg-pqsm)
* [Compare Editor's Copy to Individual Draft](https://isakruas.github.io/pqsm/#go.draft-ruas-cfrg-pqsm.diff)


## Repository Layout

* `draft-ruas-cfrg-pqsm.md`: the specification. It is the only source;
  the directories below follow it.
* [`formal/`](formal/README.md): a model of the specification in Lean 4,
  with machine-checked proofs of properties of the message formats and of
  the processing rules.
* [`formal/cryptoverif/`](formal/cryptoverif/README.md): a model of the
  cryptographic core in CryptoVerif, with computational proofs of
  confidentiality, sender hiding, forward secrecy and authentication.
* [`poc/`](poc/README.md): the implementation in C++ on BoringSSL (node
  and relay daemons), with tests, a fuzzer and test vectors.


## Contributing

See the
[guidelines for contributions](https://github.com/isakruas/pqsm/blob/main/CONTRIBUTING.md).

Contributions can be made by creating pull requests.
The GitHub interface supports creating pull requests using the Edit (✏) button.


## Command Line Usage

Formatted text and HTML versions of the draft can be built using `make`.

```sh
$ make
```

Command line usage requires that you have the necessary software installed.  See
[the instructions](https://github.com/martinthomson/i-d-template/blob/main/doc/SETUP.md).

Without that software, the same build runs in the container image of the
template:

```sh
$ docker run --rm -v "$PWD":/work -w /work --entrypoint make \
    ghcr.io/martinthomson/i-d-template-action:latest
```

