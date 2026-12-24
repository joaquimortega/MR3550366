# J. Separation (Proposition 4, Corollary 6)
`2G(t,x)=∑_{i≠j}1_{|x_i-x_j|≤t}`; `lintegral_sum_pairs`/`integral_sum_pairs` with `f=1_{r≤t}`; `r≤t⟺⟨x,y⟩≥1-t²/2`. Lemma 1:
`2𝔼G=π_L²κ∫_{max(-1,1-t²/2)}^1(1-P²/P(1)²)w=π_L²κ∫_0^{min(2,t²/2)}(1-(P(1-s)/P(1))²)(2s-s²)^{d/2-1}ds`. Lemma 4: `≤(2L(L+d)/(d+2))s`. For `d≥2`, `(2s-s²)^{d/2-1}≤(2s)^{d/2-1}`:
`∫_0^{t²/2}(2L(L+d)/(d+2))s(2s)^{d/2-1}ds=(2L(L+d)/(d+2))·2^{d/2-1}(t²/2)^{d/2+1}/(d/2+1)=L(L+d)t^{d+2}/(d+2)²` ✓. All `t≥0`.
`d=1`: `(2s-s²)^{-1/2}=(2s)^{-1/2}(1-s/2)^{-1/2}≤(2s)^{-1/2}(1-t²/4)^{-1/2}` ✓.
For `t ≥ 2` the integral stops at `s=2` and the integrand of the bound is `≥ 0`. ERRATA: the inequality `(2s-s²)^{d/2-1}≤(2s)^{d/2-1}` is false for `d=1` (the proof fails; for `L ≥ 2` no counterexample is known). Counterexample `L=1`, `t=2`: every pair counts, `G=3` a.s. (`n=3`), the bound is `8/π`. The range `t≤(d+6)/((2L+d)L)` is not enough for Corollary 6, where `t∼L^{-2+2/(d+2)}`.
`tendsto_constSep`: `π_L∼2L^d/d!` ⇒ `L²∼(d!/2)^{2/d}π_L^{2/d}`.
`measure_sepDist_le`: `n≥2` (`L≥1`): the infimum is a minimum; `sepDist≤t ⇒ G≥1`; Markov. `closePairs` is bounded by `n²`, measurable.
Asymptotic: `t_L=αn^{-(2d+2)/(d²+2d)}`, `t_L^{d+2}=α^{d+2}n^{-(2d+2)/d}`, `n^{2+2/d}t_L^{d+2}=α^{d+2}` ✓.; for `d=1` the factor `(1-t_L²/4)^{-1/2}→1`. The condition that the proof of the paper needs is `t²/2 ≤ (d+6)/((2L+d)L)`, and this is enough for Corollary 6.
