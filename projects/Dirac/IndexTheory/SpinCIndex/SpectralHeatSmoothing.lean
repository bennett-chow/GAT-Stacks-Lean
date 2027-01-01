import IndexTheory.SpinCIndex.SpectralHeatGenerator

/-!
# Strong heat differentiation for every Hilbert input without a trace sum

The bounded shifted multiplier constructs the genuine rate-weighted graph
vector at every positive time. This does not require summability of the heat
trace or compactness of the spectral index set.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The positive-time graph multiplier r exp(-tr), constructed from already
bounded original multipliers rather than assuming an unbounded generator. -/
def heatGraph (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (t : ℝ) (ht : 0 < t) : H →L[ℂ] H :=
  b.shiftedHeat rate hrate 1 t ht - b.spectralHeat rate hrate t.toNNReal

/-- The constructed vector is the original spectral graph vector of E_t u. -/
theorem heatGraph_repr (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (t : ℝ) (ht : 0 < t) (u : H) (j : ι) :
    b.repr (b.heatGraph rate hrate t ht u) j =
      (rate j : ℂ) * b.repr (b.spectralHeat rate hrate t.toNNReal u) j := by
  change b.repr (b.shiftedHeat rate hrate 1 t ht u - b.spectralHeat rate hrate t.toNNReal u) j = _
  rw [b.repr.map_sub, lp.coeFn_sub, Pi.sub_apply, b.shiftedHeat_repr,
    b.spectralHeat_repr, Real.coe_toNNReal t ht.le]
  change (((rate j + 1) ^ 1 * Real.exp (-t * rate j) : ℝ) : ℂ) * b.repr u j -
    (Real.exp (-rate j * t) : ℂ) * b.repr u j =
      (rate j : ℂ) * ((Real.exp (-rate j * t) : ℂ) * b.repr u j)
  rw [show -t * rate j = -rate j * t by ring]
  simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- Positive heat carries its already constructed graph vector to the graph
vector of the later original heat, by the semigroup law. -/
theorem spectralHeat_heatGraph (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (s : ℝ≥0) (t : ℝ) (ht : 0 < t) (u : H) :
    b.spectralHeat rate hrate s (b.heatGraph rate hrate t ht u) =
      b.heatGraph rate hrate (s + t) (by positivity) u := by
  have htadd : (s + t).toNNReal = s + t.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (s + t) (by positivity)]
  apply b.repr.injective
  ext j
  rw [b.spectralHeat_repr, b.heatGraph_repr, b.heatGraph_repr, htadd, b.spectralHeat_add]
  change _ = (rate j : ℂ) * b.repr (b.spectralHeat rate hrate s
    (b.spectralHeat rate hrate t.toNNReal u)) j
  simp only [b.spectralHeat_repr]
  ring

variable [CompleteSpace H]

/-- Every Hilbert input has a strong positive-time derivative, without a heat
trace sum. The derivative is the actual constructed rate-weighted vector. -/
theorem hasDerivAt_spectralHeat_without_trace (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (u : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal u)
      (-b.heatGraph rate hrate t ht u) t := by
  let a : ℝ := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hta : 0 < t - a := by dsimp [a]; linarith
  have hh := b.hasDerivAt_spectralHeat_of_graph rate hrate
    (b.spectralHeat rate hrate a.toNNReal u) (b.heatGraph rate hrate a ha u)
    (b.heatGraph_repr rate hrate a ha u) hta
  have hh' := hh.scomp t ((hasDerivAt_id t).sub_const a)
  simp only [one_smul] at hh'
  have he : b.spectralHeat rate hrate (t - a).toNNReal (b.heatGraph rate hrate a ha u) =
      b.heatGraph rate hrate t ht u := by
    have hc := b.spectralHeat_heatGraph rate hrate (t - a).toNNReal a ha u
    simpa only [Real.coe_toNNReal (t - a) hta.le, sub_add_cancel] using hc
  rw [he] at hh'
  apply hh'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show a < t by linarith)] with s hs
  change a < s at hs
  have htadd : (s - a).toNNReal + a.toNNReal = s.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal a ha.le,
      Real.coe_toNNReal (s - a) (by linarith), Real.coe_toNNReal s (by linarith)]
    ring
  change b.spectralHeat rate hrate s.toNNReal u =
    b.spectralHeat rate hrate (s - a).toNNReal (b.spectralHeat rate hrate a.toNNReal u)
  rw [← ContinuousLinearMap.comp_apply, ← b.spectralHeat_add, htadd]

end HilbertBasis
