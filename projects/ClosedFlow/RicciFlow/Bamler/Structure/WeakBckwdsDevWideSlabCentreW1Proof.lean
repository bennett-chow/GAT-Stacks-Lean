/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabFlatCentreSplit

/-! # (W) of (S1) over the drift of `H_n`-centres across the slab

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7268.

Target: `WeakBckwdsDevWideSlabCentreW1Statement` (`WeakBckwdsDevWideSlabFlatCentreSplit.lean`).

Proved here, with no new hypothesis:

* `ClosedUnitRicciSource.exists_isHnCenter_of_regular`: `H_n`-centres of `ν_{x, T; s}` for every
  `s ∈ [kernelStart, T]` on a row with regular kernel slab;
* `weakBckwdsDevDist_integral_le_of_isHnCenter`: on one row,
  `∫ d_s(c, ·) dν_{x, T; s} ≤ d_s(c, z) + √(H_n (T - s))` for an `H_n`-centre `z` of `ν_{x, T; s}`;
* `weakBckwdsDevWideSlabCentreW1_of_drift`: (W) over the single child
  `WeakBckwdsDevWideSlabCentreDriftStatement`, with `C₀ = C₁ + √(130 H_n)`.

**Paper check of a row-level route (J85).** A direct row-level proof is not available from
`W₁` monotonicity alone. For `s = T - τ` earlier than `T - 125` monotonicity bounds
`d_{W₁}^{g_s}(ν_{x', T; s}, ν_{c, T - 125; s}) ≤ √(125 H_n)`, but leaves the displacement
`∫ d_s(c, ·) dν_{c, T - 125; s}` of the conjugate kernel from its own base point; for `s` later
than `T - 125` it only bounds `W₁` at the earlier slice from above by the later one, i.e. it
gives lower bounds on the target. Both remaining quantities are the motion of the worldline of
`c` over a time `≤ 5`, which needs geometry near `c` (curvature control on a parabolic
neighbourhood, from the static flat limit or pseudolocality), as in line 7268. The child below
isolates exactly that: the integral is replaced by the distance between `c` and the
`H_n`-centres at the other slices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

/-- **Child (W-D): `H_n`-centres stay close across the slab** (Bamler III, line 7268; static heat
flow). For a row-maximal cone limit `L` there are `C₁` and `A₁` such that for `A ≥ A₁`, far
points `x'ᵢ` (as in (S1)) and `H_n`-centres `cᵢ` of `ν_{x'ᵢ, Tᵢ; Tᵢ - 125}` (eventually),
eventually along `L`, for every `τ ∈ [120, 130]` and every `H_n`-centre `z` of
`ν_{x'ᵢ, Tᵢ; Tᵢ - τ}`, `d_{Tᵢ - τ}(cᵢ, z) ≤ C₁`.

*Why true.* Along any subsequence pass to a further one with `𝔽`-convergence to the static
flat cone `ℛ` over the slab (lines 7186–7199) and `ν_{x'ᵢ} → μ` (line 7244). With `z'∞` as in
line 7268, `Var(μ_{-τ}, δ_{z'∞(-τ)}) ≤ C + 2n |τ - t*|` (static heat flow, `Δ d² = 2n` on the flat
part), and by lower semicontinuity of the variance every limit of `H_n`-centres of `ν_{x'ᵢ; -τ}`
lies within `√(130 H_n) + √(C + 262 n)` of the static worldline of `z'∞`; for `A ≥ A₁` these
points lie in the Euclidean region of `ℛ`, where distances converge within the correspondence.
So `C₁ = 2 (√(130 H_n) + √(C + 262 n)) + 1` works, and as `A₁` is universal the
sub-subsequence argument yields `∀ᶠ` along `L`.

*Relation to (W).* (W) and (W-D) are equivalent up to the constant `√(130 H_n)` (triangle
inequality for `W₁` against `δ_z`); (W-D) removes the integral and the measure, so that only
point convergence within `𝔽` is needed.

*Refute note.* Static flat rows `ℝⁿ`: `H_n`-centres of `ν_{x'; T - τ}` lie within `√(τ H_n)` of
`x'`, so `C₁ = √(125 H_n) + √(130 H_n)` works. -/
def WeakBckwdsDevWideSlabCentreDriftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₁ A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130, ∀ z : (X (L.subsequence k)).data.M,
      IsHnCenter (X (L.subsequence k)).data.S.base.metric (X (L.subsequence k)).kernel
        (x' (L.subsequence k)) (X (L.subsequence k)).time ((X (L.subsequence k)).time - τ) z →
      weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - τ)
        (c (L.subsequence k)) z ≤ C₁

/-! ## Row-level facts -/

/-- **`H_n`-centres at every slice of a regular kernel slab** (Bamler II, `Prop_exist_H-center`). -/
theorem ClosedUnitRicciSource.exists_isHnCenter_of_regular (X : ClosedUnitRicciSource.{u} E)
    (hn : 0 < Module.finrank ℝ E) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {s : ℝ} (has : X.kernelStart ≤ s) (hsT : s ≤ X.time) (x : X.data.M) :
    ∃ z : X.data.M, IsHnCenter X.data.S.base.metric X.kernel x X.time s z := by
  let S := X.data.S
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (S.base.metric r) y w w ≤
        deriv (fun q => (S.base.metric q).inner y w w) r := by
    intro r hr y w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  exact X.isKernel.exists_isHnCenter hg hSR has hsT le_rfl x

/-- **The first moment about any point, through an `H_n`-centre.** On one row,
`∫ d_s(c, ·) dν_{x, T; s} ≤ d_s(c, z) + √(H_n (T - s))` for an `H_n`-centre `z` of
`ν_{x, T; s}` (triangle inequality for `W₁`). -/
theorem weakBckwdsDevDist_integral_le_of_isHnCenter (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) {x c z : X.data.M}
    (hz : IsHnCenter X.data.S.base.metric X.kernel x X.time s z) :
    ∫ w, weakBckwdsDevDist X s c w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
      weakBckwdsDevDist X s c z +
        Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) := by
  let g := X.data.S.base.metric
  let μ := conjugateKernelProbability g X.kernel X.isKernel has hz.1 le_rfl x
  have htri := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac c).toProbabilityMeasure (Measure.dirac z).toProbabilityMeasure μ
  rw [riemannianWassersteinOne_dirac_dirac,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  have hcenter := hz.wassersteinOne_dirac_le X.isKernel has le_rfl
  exact htri.trans (add_le_add le_rfl hcenter)

/-! ## (W) over the child -/

/-- **(W) over (W-D).** `C₀ = C₁ + √(130 H_n)`, `A₁` from (W-D); the `H_n`-centres at the
slices `T - τ` exist once `Dᵢ ≥ 131`. -/
theorem weakBckwdsDevWideSlabCentreW1_of_drift
    (hD : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreW1Statement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, A₁, hD'⟩ := hD n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨C₁ + Real.sqrt (Hn n * 130), A₁, fun A hA R x' hx' c hc => ?_⟩
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  filter_upwards [hD' A hA R x' hx' c hc,
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin τ hτ
  set i := L.subsequence k
  have has : (X i).kernelStart ≤ (X i).time - τ := by
    linarith [hrows.kernel_start i, hτ.2]
  obtain ⟨z, hz⟩ := (X i).exists_isHnCenter_of_regular hn (hrows.regular i) has
    (by linarith [hτ.1]) (x' i)
  have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter (X i) has (c := c i) hz
  have h2 := hk τ hτ z hz
  have h3 : Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - ((X i).time - τ))) ≤
      Real.sqrt (Hn n * 130) := by
    rw [hdim]
    apply Real.sqrt_le_sqrt
    have hH := (Hn_pos n).le
    nlinarith [hτ.2]
  linarith

end RicciFlow.Bamler.Structure
