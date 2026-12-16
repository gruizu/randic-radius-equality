# Hostile referee report on the whole note (version 2), 16 December 2026

Reviewer: OpenAI GPT-6.3 Astra, run in a fresh conversation of a Base44 superagent. It read the Zenodo/GitHub PDF and was told to refute the theorem: to look for explicit counterexamples, check each lemma, check every use of Ilić's theorem, and look for circular reasoning.

**Verdict: minor issues; accept after minor revision, conditional on Ilić's theorem.** Overall confidence 97%.

It found no counterexample, no broken lemma in the proof, no circularity and no unhandled even-path exception. It said the strongest attacks were the simultaneous endpoint-weight changes in Lemma 17, the cut-vertex case of Lemma 18, and the even-path exceptions in the bridge replacement. All three survived. Each of Lemmas 5–8, 10–13 and 15–18, identity (eq:sum), Lemma 20, Lemma 21 and the final case analysis was marked "could not break it; sound".

Problems raised, and how each was handled (corrected in the repository after version 2):
1. **A false statement about prior work.** The note attributed "H(T) > rad(T) for trees" to Deng, Tang and Zhang, but H(P4) = 11/6 < 2 = rad(P4). Their result is R(T) > rad(T) + 1/15, for trees other than the even paths. This sentence is not used in the proof. Fixed.
2. **Attribution of the conjecture.** R ≥ rad − 1 is Fajtlowicz's; the stronger R ≥ rad is due to Caporossi and Hansen. Fixed.
3. **Scope of the path formula.** R(P_2s) = s − 3/2 + √2 holds only for s ≥ 2. Fixed.
4. **Reference for the independence of square roots.** Besicovitch (1940) is now cited.
5. **Dependency order.** A sentence now says that Corollary 3 is proved before Theorem 2.
6. **Optional:** Section 7 only needs R(F) ≥ rad(F). Not changed.

The reviewer's two subagents timed out without producing results, so they add no evidence either way.
