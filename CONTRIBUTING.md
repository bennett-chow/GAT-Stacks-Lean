# Publishing a Lean formalization in GAT Stacks

Start with the mathematical result. State its hypotheses, conclusion and exact role in the written proof. For a calculation, give the formula that the reader has to supply. For a conditional result, identify who establishes the hypotheses.

## Generous attribution

Ask whose work made this particular proof possible. Give a name, a contribution and a link beside the result. Trace substantial adaptations through intermediate libraries to the original source. Distinguish the proof, its formalization, a port and a library import. Credit collective work in the form its authors request. Include support for figures and small calculations.

Use the source revision, its own acknowledgments, notices and contributor accounts. A repeated header, repository owner or commit alone cannot settle authorship. Ask about uncertain roles before assigning them. Keep private information private. Preserve notices, licenses, historical editions and verification records.

Check the result in the subject reading and the central Lean guide, then follow the links to the project and the original implementation. Update the [shared credits](projects/CREDITS.md) and [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/) when a new contribution or a correction belongs there. To suggest a public correction, [identify the passage and source](https://github.com/bennett-chow/GAT-Stacks-Lean/issues).

## Credit and source

1. Identify the source revision, theorem names, imports, toolchain, dependency lock and existing verification records. Keep versions and alternative proofs distinct.
2. Credit the authors of the mathematics, the formalization and the code used or adapted. Check the source headers, history, citation files, notices and acknowledgments. Preserve author and assistance credits, copyright, licenses and notices. Confirm permission to publish each contribution.
3. Link directly to a public upstream project at the cited revision. For authorized private work, prepare a clean publication copy from an explicit list of files, including the local imports needed to use them. Leave private history, correspondence, credentials, personal contact details, machine paths and internal notes out of the copy. Inspect the actual files and commits to be published.
4. Preserve the originals and their check records. Record any changes to comments and the hashes of both versions. Route changes to formal code through the formalization authors. Report which version was checked, by whom, and how.

## Two ways to find the same result

Use the subject names and boundaries of the [Stacks directory](https://ricciflow.org/sitemap/). List subjects alphabetically. Within each subject introduce each branch in one sentence, then give its results in mathematical order. Give a subtopic its own README when readers need to choose among several results.

Use the same title, scope, credits and links at the point of use and in the central Lean guide. Link each application to the exact step and provide a return to that application. Maintain the index by declaration name.

- **Complete Lean formalization** goes with the full statement proved. Give the formalization authors, then GitHub repository · Paper · Theorem in Lean · Proof guide · Verify locally.
- **Selected results formalized in Lean** goes with the contributors and a sentence explaining what follows from what, and what the written proof supplies. Use Results in Lean for the collection or name the individual calculation.

Omit links for resources that do not exist. Keep previous addresses, downloads and dated records working. Check the public copy without signing in. Follow the links from both guides, from a declaration name and back to the mathematics. Report publication, link checks and proof verification separately.
