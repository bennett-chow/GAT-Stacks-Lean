/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointclasses

/-! # The reference metric on the full resolution -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- The Fubini–Study metric in horizontal homogeneous coordinates.
Every local lift with the chosen central value and horizontal normalization
computes the same real quadratic form. -/
def nativeDiscPointFubini {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] {l : ℕ} (V : Y → EuclideanSpace ℂ (Fin l))
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) : Prop :=
  CanonicalKahlerPotential.IsKahler h ∧
  ∀ (γ : F → Y) (p : F), ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ γ p →
    ∀ Z : F → EuclideanSpace ℂ (Fin l), ContDiffAt ℂ 2 Z p → Z p = V (γ p) →
      (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
      ∀ u : F, let U := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) γ p u
        h.inner (γ p) U U = ‖fderiv ℂ Z p u‖ ^ 2

/-- Use the projective Levi calculation on an arbitrary finite dimensional
complex model. No prior metric or comparison constant on the resolution. -/
def nativeDiscMarkingPointfubiniContract : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
    ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1,
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
    let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
      s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
    let Q := fderiv ℝ (fderiv ℝ F) z
    let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
    ContDiffAt ℝ ∞ F z ∧
    H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
    (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H) →
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    ∃! h : SmoothRiemannianMetric 𝓘(ℝ, F) Y, nativeDiscPointFubini V h

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open FCapacityCanonicalApproximation
open private section_lifts section_smooth
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSection
open private ray_formula from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays
open private tangent_normalize from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private fubini_line fubini_unique fubini_glue from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFubini
open private affine_relation affine_velocity from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingComparison

private lemma resolution_line (hp :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
      ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1,
      let c := 1 - t ^ 2
      let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
      let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
        s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
      let Q := fderiv ℝ (fderiv ℝ F) z
      let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
      ContDiffAt ℝ ∞ F z ∧
      H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
      (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H)
    {N : Type*} {A : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (Z : N → A) (p v : N) (w : A) (q : N → ℝ)
    (hZ : ContDiffAt ℂ 2 Z p) (hz : ‖Z p‖ = 1)
    (hl : ∀ᶠ y in 𝓝 p, inner ℂ (Z p) (Z y) = 1)
    (hq : 0 < q p) (he : ∀ᶠ y in 𝓝 p, q y = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2) :
    ContDiffAt ℝ 2 (fun y => (-(1 / 2) : ℝ) * Real.log (q y)) p →
    nativeDiscLevi (fun y => (-(1 / 2) : ℝ) * Real.log (q y)) p v =
      ‖fderiv ℂ Z p v‖ ^ 2 := by
  intro hs
  let L : ℂ →L[ℂ] N := ContinuousLinearMap.toSpanSingleton ℂ v
  let d := fun z : ℂ => L z + p
  have hd : ContDiffAt ℂ 2 d 0 := L.contDiff.contDiffAt.add contDiffAt_const
  have h₀ : d 0 = p := by simp [d]
  have hd' : fderiv ℂ d 0 1 = v := by
    simp only [d, fderiv_add_const, ContinuousLinearMap.fderiv]
    simp [L]
  have hc : Tendsto d (𝓝 0) (𝓝 p) := h₀ ▸ hd.continuousAt.tendsto
  have hz' : ContDiffAt ℂ 2 Z (d 0) := h₀.symm ▸ hZ
  have h := fubini_line hp (Z ∘ d) 0 1 w (q ∘ d) (hz'.comp 0 hd)
    (by simpa only [Function.comp_apply, h₀] using hz)
    (by simpa only [Function.comp_apply, h₀] using hc.eventually hl)
    (by simpa only [Function.comp_apply, h₀] using hq) (hc.eventually he)
  have hu := (native_disc_pullback d (fun y => (-(1 / 2) : ℝ) * Real.log (q y)) 0
    hd (by rwa [h₀])).2 1
  rw [fderiv_comp 0 (hz'.differentiableAt (by decide)) (hd.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply, hd', h₀] at h
  rw [hd', h₀] at hu
  exact hu.symm.trans h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "II" => 𝓘(ℝ, E)

omit [FiniteDimensional ℂ E] in
private lemma resolution_chart {k : ℕ} (V : M → EuclideanSpace ℂ (Fin k))
    (hv : ∀ y, ‖V y‖ = 1)
    (hw : ∀ y, let q := chartAt E y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : E → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x)))
    (x : M) :
    ∃ (γ : E → M) (p : E), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ γ p ∧ γ p = x ∧
      Function.Surjective (mfderiv II II γ p) ∧
      ∃ Z : E → EuclideanSpace ℂ (Fin k), ContDiffAt ℂ 2 Z p ∧ Z p = V (γ p) ∧
        (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) ∧
        ∀ v, v ≠ 0 → 0 < ‖fderiv ℂ Z p v‖ ^ 2 := by
  let q := chartAt E x
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hr := ComplexManifold.maximalAtlas_real hq
  have hd : q.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have hx : x ∈ q.source := mem_chart_source E x
  refine ⟨q.symm, q x, contMDiffAt_symm_of_mem_maximalAtlas hq (q.map_source hx),
    q.left_inv hx, (hd.symm.mfderiv_bijective (q.map_source hx)).2, ?_⟩
  obtain ⟨W, L, ha, hi, hl⟩ := hw x
  have he : ∀ᶠ z in 𝓝 (q x), L (W z) = 1 ∧ ∃ r : ℂ, V (q.symm z) = r • W z := by
    have ht : Tendsto q.symm (𝓝 (q x)) (𝓝 x) :=
      by simpa only [q.left_inv hx] using (q.continuousAt_symm (q.map_source hx)).tendsto
    filter_upwards [ht.eventually hl, q.open_target.mem_nhds (q.map_source hx)] with z hz h
    simpa only [q, (chartAt E x).right_inv h] using hz
  have hW : ContDiffAt ℂ 2 W (q x) := ha.contDiffAt
  obtain ⟨Z, hZ, hz, hloc, -⟩ :=
    tangent_normalize (V ∘ q.symm) W (q x) (hv _) hW (he.mono fun _ h => h.2)
  refine ⟨Z, hZ, hz, hloc, ?_⟩
  intro v hn
  have h₁ := affine_velocity L Z W (q x) v (hZ.differentiableAt (by decide))
    (hW.differentiableAt (by decide)) ((congrArg norm hz).trans (hv _)) (by
      filter_upwards [hloc, he] with y hy h
      exact affine_relation L _ _ _ (hv _) h.1 h.2 hy.1)
  apply pow_pos
  apply norm_pos_iff.mpr
  intro h
  rw [h, norm_zero, mul_zero] at h₁
  exact hn (hi ((norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))).trans (_root_.map_zero _).symm))

/-- Pull each horizontal calculation back to one complex line. The local potentials
agree as forms by polarization, and the original rank gives strict positivity.
All lift tests hold for the resulting metric and determine it uniquely. -/
theorem native_disc_marking_pointfubini : nativeDiscMarkingPointfubiniContract := by
  intro hp N _ _ _ S _ _ _ _ _ k W hv hw
  let A := EuclideanSpace ℂ (Fin k)
  have hcharts := resolution_chart (E := N) W hv hw
  have hs (b : S) : ContMDiff 𝓘(ℝ, N) 𝓘(ℝ) ∞ (fun x => ‖inner ℂ (W b) (W x)‖ ^ 2) := by
    intro y
    obtain ⟨Z, hz⟩ := section_lifts W hw y
    exact section_smooth W hv (innerSL ℂ (W b)) 1 (innerSL ℂ (W b)).contDiff
      (by intro r z; rw [_root_.map_smul, pow_one, smul_eq_mul]) y Z
      hz.self_of_nhds.2.2 (hz.mono fun _ h' => h'.1)
  let q := fun b x => ‖inner ℂ (W b) (W x)‖ ^ 2
  let H := fun b x => (-(1 / 2) : ℝ) * Real.log (q b x)
  have hpos (b : S) : 0 < q b b := by simp [q, inner_self_eq_norm_sq_to_K, hv]
  have ext (b : S) : ∃ f : C^∞⟮𝓘(ℝ, N), S; ℝ⟯, (⇑f =ᶠ[𝓝 b] H b) := by
    have ho : IsOpen {x | 0 < q b x} := isOpen_lt continuous_const (hs b).continuous
    obtain ⟨f, he⟩ := smooth_extension isCompact_singleton ho
      (singleton_subset_iff.mpr (hpos b)) (H b) (fun x hx =>
        contMDiffAt_const.mul ((Real.contDiffAt_log.mpr
          (show 0 < q b x from hx).ne').contMDiffAt.comp x (hs b x)))
    exact ⟨f, he b (mem_singleton _)⟩
  choose L hL using ext
  let B := fun b => manifoldDdc J (L b) (L b).contMDiff
  have hval (γ : N → S) (p : N) (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p)
      (Z : N → A) (hz : ContDiffAt ℂ 2 Z p) (hZ : Z p = W (γ p))
      (hl : ∀ᶠ y in 𝓝 p, (∃ r : ℂ, W (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1)
      (b : S) (hb : 0 < q b (γ p)) (he : ⇑(L b) =ᶠ[𝓝 (γ p)] H b) (v : N) :
      let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p v
      B b (γ p) ![U, J (γ p) U] = ‖fderiv ℂ Z p v‖ ^ 2 := by
    have hq : ∀ᶠ y in 𝓝 p, (q b ∘ γ) y = ‖inner ℂ (W b) (Z y)‖ ^ 2 / ‖Z y‖ ^ 2 := by
      filter_upwards [hl] with y hy
      obtain ⟨r, hr⟩ := hy.1
      exact ray_formula (W b) (hv _) hr
    have h₁ := resolution_line hp Z p v (W b) (q b ∘ γ) hz
      ((congrArg norm hZ).trans (hv _)) (hl.mono fun _ hy => hy.2) hb hq
    have h₂ := native_disc_intrinsic_levi (L b) γ p (H b ∘ γ) hγ
      (he.symm.comp_tendsto hγ.continuousAt)
    exact (h₂.2 v).symm.trans (h₁ h₂.1)
  have he (x : S) : ∀ᶠ y in 𝓝 x, B y y = B x y := by
    filter_upwards [(hs x x).continuousAt.eventually (Ioi_mem_nhds (hpos x)),
      (hL x).eventuallyEq_nhds] with y hy hl
    apply fubini_unique _ _ (isReal11_manifoldDdc (L y).contMDiff)
      (isReal11_manifoldDdc (L x).contMDiff)
    obtain ⟨γ, p, hγ, rfl, hsur, Z, hz, hZ, hloc, _⟩ := hcharts y
    intro u
    obtain ⟨v, rfl⟩ := hsur u
    have eq := hval γ p hγ Z hz hZ hloc
    exact (eq _ (hpos _) (hL _) v).trans (eq x hy hl v).symm
  have hstrict (x : S) : FCapacityCanonicalApproximation.PosAt (B x) x := by
    obtain ⟨γ, p, hγ, rfl, hsur, Z, hz, hZ, hloc, hd⟩ := hcharts x
    intro u hu
    obtain ⟨v, rfl⟩ := hsur u
    rw [hval γ p hγ Z hz hZ hloc _ (hpos _) (hL _) v]
    exact hd v (fun h => hu (by rw [h]; exact (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p).map_zero))
  obtain ⟨g, hg, hdiag⟩ := fubini_glue L B (fun _ => rfl) he hstrict
  have hfs : nativeDiscPointFubini W g :=
    ⟨hg, fun γ p hγ Z hz hZ hl u =>
      (hdiag _ _).trans (hval γ p hγ Z hz hZ hl _ (hpos _) (hL _) u)⟩
  refine ⟨g, hfs, ?_⟩
  intro m hm
  apply SmoothRiemannianMetric.ext_inner
  intro x
  obtain ⟨γ, p, hγ, rfl, hsur, Z, hz, hZ, hl, -⟩ := hcharts x
  have hd (u : TangentSpace 𝓘(ℝ, N) (γ p)) :
      m.inner (γ p) u u = g.inner (γ p) u u := by
    obtain ⟨v, rfl⟩ := hsur u
    exact (hm.2 γ p hγ Z hz hZ hl v).trans (hfs.2 γ p hγ Z hz hZ hl v).symm
  intro u v
  have hu := hd (u + v)
  simp only [_root_.map_add, _root_.add_apply, m.symm (γ p) v u, g.symm (γ p) v u] at hu
  linarith only [hu, hd u, hd v]

end DifferentialGeometry.PDE.RicciFlow
end
