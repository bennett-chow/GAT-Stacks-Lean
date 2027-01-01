/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone

/-! # The radial identities in dimension `n`, closed over two window children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror of
`ConeLimitRadialIdentities` and `ConeLimitRadialWindow`. For `q∞ = 4τ∞(f∞ - W∞) - |y∞|²` on
a static split limit `L : SplitStaticLimitGen n k`, the frozen sub-child
`RadialIdentitiesStatementGen` asks for `q∞ ≥ 0`, `∇²q∞ = 2(g∞ - Σ dyₐ ⊗ dyₐ)`,
`|∇q∞|² = 4q∞` and `|∇(q∞ + c yₐ)|² = |∇q∞|² + c²`.

`radialIdentitiesGen_of_window` closes it over two children:

* `RadialWindowConvergenceStatementGen`: around every compact chart set there is a time
  window of smooth convergence (`RadialWindowGen`);
* `RadialWindowTransferStatementGen`: on every such window the limit radial potential
  satisfies the Hessian, energy and pairing identities.

Evaluating the window at `σ = 0` gives the three slice identities; `q∞ ≥ 0` is
`4q∞ = |∇q∞|²`, and the last identity is the expansion of `|∇q∞ + c∇yₐ|²` with the
pairing identity and the unit coordinate gradients (`normGradSqFun_coordinate`, from the
local splitting alone). Unlike the four-dimensional route, the integral (test) forms of the
energy and pairing identities are not needed: the window gives them pointwise.

Changes from dimension four: `𝓡 4 → 𝓡 n` and the splitting factor `ℝ^{4-k} → ℝ^{n-k}`;
the two children carry `k < n`, which the frozen statement also carries. No identity above
depends on the dimension.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit almost radial potential is smooth. -/
theorem radialPotential_contMDiff (L : SplitStaticLimitGen n k X y t) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L.radialPotential := by
  unfold radialPotential
  exact (contMDiff_const.mul (L.potential_smooth.sub contMDiff_const)).sub
    (contMDiff_finsetSum fun a _ => (L.coordinate_smooth a).pow 2)

/-- Expansion of `|∇(q + c y)|²` on the limit. -/
theorem normGradSqFun_add_const_mul (L : SplitStaticLimitGen n k X y t) {q w : L.Limit → ℝ}
    (x : L.Limit) (hq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) q x)
    (hw : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) w x) (c : ℝ) :
    normGradSqFun L.metric (fun z => q z + c * w z) x =
      normGradSqFun L.metric q x +
        2 * c * L.metric.inner x (gradFun L.metric q x) (gradFun L.metric w x) +
        c ^ 2 * normGradSqFun L.metric w x := by
  change L.metric.inner x (gradFun L.metric (q + c • w) x) (gradFun L.metric (q + c • w) x) = _
  rw [DifferentialGeometry.Geometry.Operator.gradFun_add L.metric hq (hw.const_smul c),
    DifferentialGeometry.Geometry.Operator.gradFun_const_smul L.metric c hw]
  simp only [normGradSqFun_def, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [L.metric.symm x (gradFun L.metric w x) (gradFun L.metric q x)]
  ring

/-- The limit coordinates have unit gradient: in the local isometric splitting
chart `ψ`, `∇yₐ = dψ (0, eₐ)`. -/
theorem normGradSqFun_coordinate (L : SplitStaticLimitGen n k X y t) (x : L.Limit) (a : Fin k) :
    normGradSqFun L.metric (L.coordinate a) x = 1 := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z, hz, rfl⟩, hdinj, hcoord, hmetric, -⟩ := L.local_split x
  let D : (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single a 1
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))
      (𝓡 n) ψ z :=
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  have hyd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z) :=
    ((L.coordinate_smooth a) (ψ z)).mdifferentiableAt (by simp)
  let ℓ : (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - k))) (EuclideanSpace ℝ (Fin k)))
  have hev : (L.coordinate a ∘ ψ) =ᶠ[𝓝 z] ℓ :=
    Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp a
  have hℓ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ)
      (L.coordinate a ∘ ψ) z = ℓ := by
    rw [hev.mfderiv_eq]
    exact ℓ.mfderiv_eq
  have hderiv (w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) :
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z) (D w) = w.2 a := by
    have hc := mfderiv_comp z hyd hψd
    rw [hℓ] at hc
    have := congrArg (fun T => T w) hc
    exact this.symm
  have hsurj : Function.Surjective D := by
    have hinj := hdinj z hz
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (D : (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n))) hinj
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega)).mp
      hinj
  have hgrad : D (0, e) = gradFun L.metric (L.coordinate a) (ψ z) := by
    refine gradFun_unique L.metric (L.coordinate a) fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have hw : D w = D (w.1, 0) + D (0, w.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0) + D (0, w.2)) =
        L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0)) +
          L.metric.inner (ψ z) (D (0, e)) (D (0, w.2)) := map_add _ _ _
    rw [hderiv w, hw, hadd]
    have h1 := (hmetric z hz (w.1, 0) (0, e)).2
    have h2 := (hmetric z hz (0, e) (0, w.2)).1
    rw [L.metric.symm] at h1
    change L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0)) = 0 at h1
    change L.metric.inner (ψ z) (D (0, e)) (D (0, w.2)) = inner ℝ e w.2 at h2
    rw [h1, h2, EuclideanSpace.inner_single_left]
    simp
  rw [normGradSqFun_def, ← hgrad]
  have h2 := (hmetric z hz (0, e) (0, e)).1
  change L.metric.inner (ψ z) (D (0, e)) (D (0, e)) = inner ℝ e e at h2
  rw [h2, EuclideanSpace.inner_single_left]
  simp [e]

end SplitStaticLimitGen

/-- A time window of smooth convergence around a compact set `K` of a chart `c` of a
static split limit in dimension `n`, along a further subsequence: row metrics, conjugate
kernel potentials and splitting coordinates at the times `t i + σ`, pulled back by the
limit charts (the dimension-`n` `RadialWindow`). -/
structure RadialWindowGen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The further subsequence (of `L.subsequence`). -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The half width `η` of the time window. -/
  width : ℝ
  /-- The window is nondegenerate. -/
  width_pos : 0 < width
  /-- The window stays well inside the slab before the poles. -/
  width_le : width ≤ 1 / 2
  /-- The open chart neighbourhood `U` of `K`. -/
  nbhd : Set (EuclideanSpace ℝ (Fin n))
  /-- The neighbourhood is open. -/
  nbhd_open : IsOpen nbhd
  /-- It contains `K`. -/
  subset_nbhd : K ⊆ nbhd
  /-- It lies in the chart target. -/
  nbhd_subset : nbhd ⊆ c.target
  /-- The limit potentials `f∞(σ)`. -/
  potential : ℝ → L.Limit → ℝ
  /-- The limit coordinates `y∞(σ)`. -/
  coordinate : Fin k → ℝ → L.Limit → ℝ
  /-- At `σ = 0` the potential is the slice potential. -/
  potential_zero : potential 0 = L.potential
  /-- At `σ = 0` the coordinates are the slice coordinates. -/
  coordinate_zero : ∀ a, coordinate a 0 = L.coordinate a
  /-- Joint smoothness of the limit potentials in the chart. -/
  potential_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) => potential p.1 (c.symm p.2))
    (Ioo (-width) width ×ˢ nbhd)
  /-- Joint smoothness of the limit coordinates in the chart. -/
  coordinate_smooth : ∀ a, ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) => coordinate a p.1 (c.symm p.2))
    (Ioo (-width) width ×ˢ nbhd)
  /-- The pulled back row metrics converge to the static limit metric on the window. -/
  metric_converges : ∀ K' ⊆ nbhd, IsCompact K' → ∀ p : ℕ,
    MapCPConvergenceOn
      (Icc (-width) width ×ˢ (K' ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
      (fun i => rowMetricCoord (X (L.subsequence (subsequence i))).data.S.base.metric
        (t (L.subsequence (subsequence i))) (L.chart (subsequence i)) c)
      (limitMetricCoord L.metric c)
  /-- Smooth convergence of the conjugate kernel potentials on the window. -/
  potential_converges : MapCInfConvergenceOnCompacts (Ioo (-width) width ×ˢ nbhd)
    (fun i (p : ℝ × EuclideanSpace ℝ (Fin n)) =>
      kernelPotential (X (L.subsequence (subsequence i))).data.S.base.metric
        (X (L.subsequence (subsequence i))).kernel (t (L.subsequence (subsequence i)) + p.1)
        (X (L.subsequence (subsequence i))).time
        (X (L.subsequence (subsequence i))).data.basepoint
        (L.chart (subsequence i) (c.symm p.2)))
    (fun p => potential p.1 (c.symm p.2))
  /-- Smooth convergence of the splitting coordinates on the window. -/
  coordinate_converges : ∀ a : Fin k, MapCInfConvergenceOnCompacts
    (Ioo (-width) width ×ˢ nbhd)
    (fun i (p : ℝ × EuclideanSpace ℝ (Fin n)) =>
      y (L.subsequence (subsequence i)) a (t (L.subsequence (subsequence i)) + p.1)
        (L.chart (subsequence i) (c.symm p.2)))
    (fun p => coordinate a p.1 (c.symm p.2))

namespace RadialWindowGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The limit almost radial potential `q∞(σ) = 4(τ∞ - σ)(f∞(σ) - W∞) - |y∞(σ)|²`. -/
def radialPotential (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  4 * (L.age - σ) * (R.potential σ x - L.entropy) - ∑ a : Fin k, R.coordinate a σ x ^ 2

/-- At `σ = 0` the window radial potential is the slice radial potential. -/
theorem radialPotential_zero (R : RadialWindowGen L c K) :
    R.radialPotential 0 = L.radialPotential := by
  funext x
  simp only [radialPotential, SplitStaticLimitGen.radialPotential, sub_zero, R.potential_zero,
    R.coordinate_zero]

end RadialWindowGen

/-- **Child (time-window convergence), dimension `n`.** Around every compact set of every
chart of a static split limit of the rows there is a time window of smooth convergence. -/
def RadialWindowConvergenceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ c.target →
    Nonempty (RadialWindowGen L c K)

/-- **Child (row-bound transfer), dimension `n`.** On every window of smooth convergence the
limit radial potential satisfies the Hessian, energy and pairing identities. -/
def RadialWindowTransferStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
  ∀ σ ∈ Ioo (-R.width) R.width, ∀ z ∈ R.nbhd,
    hessTensorAt L.metric (R.radialPotential σ) (c.symm z) =
        (2 : ℝ) • (metricTensor0S L.metric (c.symm z) - ∑ a : Fin k,
          (differential1FormFun (I := 𝓡 n) (R.coordinate a σ) (c.symm z)).product
            (differential1FormFun (I := 𝓡 n) (R.coordinate a σ) (c.symm z))) ∧
      normGradSqFun L.metric (R.radialPotential σ) (c.symm z) =
        4 * R.radialPotential σ (c.symm z) ∧
      ∀ a : Fin k,
        L.metric.inner (c.symm z) (gradFun L.metric (R.radialPotential σ) (c.symm z))
          (gradFun L.metric (R.coordinate a σ) (c.symm z)) = 0

/-- The three slice identities at every point, from the two window children. -/
theorem radialSliceIdentitiesGen_of_window {n k : ℕ}
    (hW : RadialWindowConvergenceStatementGen.{u} E n k)
    (hT : RadialWindowTransferStatementGen.{u} E n k) (hdim : Module.finrank ℝ E = n)
    (hk : k < n) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (x : L.Limit) :
    hessTensorAt L.metric L.radialPotential x =
        (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
          (differential1FormFun (I := 𝓡 n) (L.coordinate a) x).product
            (differential1FormFun (I := 𝓡 n) (L.coordinate a) x)) ∧
      normGradSqFun L.metric L.radialPotential x = 4 * L.radialPotential x ∧
      ∀ a : Fin k, L.metric.inner x (gradFun L.metric L.radialPotential x)
        (gradFun L.metric (L.coordinate a) x) = 0 := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ x
  have hxs : x ∈ c.source := mem_chart_source _ x
  have hx : c x ∈ c.target := c.map_source hxs
  obtain ⟨R⟩ := hW hdim hk A X δ y hrows hself t hage L c hc {c x} isCompact_singleton
    (singleton_subset_iff.mpr hx)
  have hz : c x ∈ R.nbhd := R.subset_nbhd rfl
  have h0 : (0 : ℝ) ∈ Ioo (-R.width) R.width := ⟨by linarith [R.width_pos], R.width_pos⟩
  have h := hT hdim hk A X δ y hrows hself t hage L c hc {c x} R 0 h0 (c x) hz
  rw [c.left_inv hxs, R.radialPotential_zero] at h
  simp only [R.coordinate_zero] at h
  exact h

/-- **The radial identities in dimension `n`**, closed over the two window children. -/
theorem radialIdentitiesGen_of_window {n k : ℕ}
    (hW : RadialWindowConvergenceStatementGen.{u} E n k)
    (hT : RadialWindowTransferStatementGen.{u} E n k) :
    RadialIdentitiesStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows hself t hage L x
  obtain ⟨hH, hEx, hP⟩ := radialSliceIdentitiesGen_of_window hW hT hdim hk hrows hself hage L x
  refine ⟨?_, hH, hEx, ?_⟩
  · have h0 := normGradSqFun_nonneg L.metric L.radialPotential x
    linarith
  · intro a c
    have hq := (L.radialPotential_contMDiff x).mdifferentiableAt (by simp)
    have hw := ((L.coordinate_smooth a) x).mdifferentiableAt (by simp)
    rw [L.normGradSqFun_add_const_mul x hq hw c, hP a, L.normGradSqFun_coordinate x a]
    ring

end RicciFlow.Bamler.Structure
