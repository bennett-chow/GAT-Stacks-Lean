/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.SuperlevelFlow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.NormalCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.CompactBandFlow
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Transport of a spherical regular level through the entire exterior

Following Law, §2.1, equations (2.9)–(2.10), we fix the initial identification of
the level before transporting it. The lower bound for the gradient gives the
complete normal flow, and transporting back to the initial level proves that
the chart covers the full superlevel set.
-/

noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Manifold
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

omit [SigmaCompactSpace M] [ConnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_of_level_transport
    (hham : ∀ x, metricScalarAt g x + normGradSqFun g f x = 1)
    {a c : ℝ} (ha : 0 < a) (hc : a < c)
    (ι : S → M) (hι : IsSmoothEmbedding (𝓡 3) I₄ ∞ ι) (hlevel : range ι = {x | f x = c})
    (X : Cₛ^∞⟮I₄; Euc 4, TangentSpace I₄⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hXN : ∀ x, a < f x → X x = Gradient.normalizedGradient g f x)
    (hmove : ∀ y, a < f y → ∀ b, a < b → f (curveAt X hcomplete y (b - f y)) = b) :
    ∃ C : NormalEndChart g f, C.start = a ∧ ∀ θ : S, C.chart (c • (θ : Euc 4)) = ι θ := by
  classical
  let D := curveAtDiffeomorph X X.contMDiff hcomplete
  have hD : ContMDiff (ModelWithCorners.prod 𝓘(ℝ) I₄) I₄ ∞ (fun p : ℝ × M => D p.1 p.2) :=
    contMDiff_curveAt X X.contMDiff hcomplete
  have hbase (θ : S) : f (ι θ) = c := by
    have h := mem_range_self θ (f := ι)
    rwa [hlevel] at h
  let U := {q : S × ℝ | a < q.2}
  let F (q : S × ℝ) := D (q.2 - c) (ι q.1)
  let B (y : M) := D (c - f y) y
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_snd
  have hF : ContMDiff P I₄ ∞ F := hD.comp
    ((contMDiff_snd.sub contMDiff_const).prodMk (hι.contMDiff.comp contMDiff_fst))
  have hB : ContMDiff I₄ I₄ ∞ B := hD.comp ((contMDiff_const.sub f.contMDiff).prodMk contMDiff_id)
  have hheight (q : S × ℝ) (hq : q ∈ U) : f (F q) = q.2 := by
    have h := hmove (ι q.1) (hbase q.1 ▸ hc) q.2 hq
    rwa [hbase] at h
  have hback (q : S × ℝ) (hq : q ∈ U) : B (F q) = ι q.1 := by
    change D (c - f (F q)) (D (q.2 - c) (ι q.1)) = _
    rw [hheight q hq, ← neg_sub]
    exact (D (q.2 - c)).symm_apply_apply _
  have hloc : IsLocalDiffeomorphOn P I₄ ∞ F U := by
    rintro ⟨q, hq⟩
    apply isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hF
      (BoundarylessManifold.isInteriorPoint (x := q))
    · simp [Module.finrank_prod]
    have h₁ : B ∘ F =ᶠ[𝓝 q] ι ∘ Prod.fst :=
      eventuallyEq_of_mem (hU.mem_nhds hq) hback
    have h₂ : f ∘ F =ᶠ[𝓝 q] Prod.snd :=
      eventuallyEq_of_mem (hU.mem_nhds hq) hheight
    have hdf₁ := h₁.mfderiv_eq (I := P) (I' := I₄)
    rw [mfderiv_comp q (hB.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
      mfderiv_comp q (hι.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      mfderiv_fst] at hdf₁
    have hdf₂ := h₂.mfderiv_eq (I := P) (I' := 𝓘(ℝ))
    rw [mfderiv_comp q (f.contMDiff.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
      mfderiv_snd] at hdf₂
    intro v w hvw
    apply Prod.ext
    · apply hι.isImmersion.mfderiv_injective (by simp) q.1
      have h (v : TangentSpace P q) := congrArg (fun L => (L : TangentSpace P q →L[ℝ] _) v) hdf₁
      exact (h v).symm.trans ((congrArg (mfderiv I₄ I₄ B (F q)) hvw).trans (h w))
    · have h (v : TangentSpace P q) := congrArg (fun L => (L : TangentSpace P q →L[ℝ] _) v) hdf₂
      exact (h v).symm.trans ((congrArg (mfderiv I₄ 𝓘(ℝ) f (F q)) hvw).trans (h w))
  have hinj : InjOn F U := by
    intro q hq r hr heq
    exact Prod.ext (hι.isEmbedding.injective ((hback q hq).symm.trans
      ((congrArg B heq).trans (hback r hr)))) ((hheight q hq).symm.trans
      ((congrArg f heq).trans (hheight r hr)))
  have himage : F '' U = {y | a < f y} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      change a < f (F q)
      rwa [hheight q hq]
    · intro hy
      have hmem : B y ∈ range ι := by rw [hlevel]; exact hmove y hy c hc
      obtain ⟨θ, hθ⟩ := hmem
      refine ⟨(θ, f y), hy, ?_⟩
      change D (f y - c) (ι θ) = y
      rw [hθ]
      change D (f y - c) (D (c - f y) y) = y
      rw [← neg_sub (f y) c]
      exact (D (f y - c)).apply_symm_apply y
  let _ : Nonempty S := ⟨⟨north, mem_sphere_zero_iff_norm.mpr norm_north⟩⟩
  obtain ⟨Φ, hsrc, htgt, hΦ⟩ := exists_partialDiffeomorph_of_injOn hU hloc hinj
  have hΦheight (q) (hq : q ∈ Φ.source) : f (Φ q) = q.2 := by
    rw [show Φ q = F q from congrFun hΦ q]
    exact hheight q (hsrc ▸ hq)
  have hΦflow (q) (hq : q ∈ Φ.source) : mfderiv P I₄ Φ q (0, 1) =
      (1 - metricScalarAt g (Φ q))⁻¹ • gradFun g f (Φ q) := by
    have hqU : q ∈ U := hsrc ▸ hq
    have hq' : a < f (F q) := (hheight q hqU).symm ▸ (show a < q.2 from hqU)
    rw [hΦ, mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp)), map_zero, zero_add]
    let γ := curveAt X hcomplete (ι q.1)
    have hγ := curveAt_integralCurve X hcomplete (ι q.1)
    have hshift := ((hasDerivAt_id q.2).sub_const c).hasFDerivAt.hasMFDerivAt_model
    change mfderiv 𝓘(ℝ) I₄ (γ ∘ fun s => s - c) q.2 1 = _
    have hvel := (hγ (q.2 - c)).comp q.2 hshift
    have hpoint := congrArg (fun L => (L : ℝ →L[ℝ] TangentSpace I₄ (F q)) 1) hvel.mfderiv
    apply hpoint.trans
    change ((1 : ℝ) * 1) • X (F q) = _
    rw [one_mul, one_smul, hXN _ hq']
    have he : normGradSqFun g f (F q) = 1 - metricScalarAt g (F q) := by linarith [hham (F q)]
    exact congrArg (fun z : ℝ => z⁻¹ • gradFun g f (F q)) he
  let C := ofPolarFlow a ha Φ hsrc (htgt.trans himage) hΦheight hΦflow
  refine ⟨C, rfl, fun θ => ?_⟩
  let e := Riemannian.euclideanPolarDiffeomorph (E := Euc 4) (n := 3)
  have hθ : (θ,c) ∈ e.source := ha.trans hc
  change Φ (e.symm (e (θ, c))) = ι θ
  apply (congrArg (fun q : S × ℝ => Φ q) (e.left_inv hθ)).trans
  rw [hΦ]
  change D (c-c) (ι θ) = ι θ
  rw [sub_self]
  exact curveAt_zero _ _ _

/-- A spherical level and small scalar curvature on the exterior suffice to
construct the normal chart. The chosen identification at height `c` is preserved. -/
theorem exists_of_sphericalLevel
    (hg : RiemannianMetricComplete g)
    (hham : ∀ x, metricScalarAt g x + normGradSqFun g f x = 1)
    {a c : ℝ} (ha : 0 < a) (hc : a < c)
    (hR : ∀ x, a < f x → metricScalarAt g x ≤ 1 / 2)
    (ι : S → M) (hι : IsSmoothEmbedding (𝓡 3) I₄ ∞ ι)
    (hlevel : range ι = {x | f x = c}) :
    ∃ C : NormalEndChart g f, C.start = a ∧ ∀ θ : S, C.chart (c • (θ : Euc 4)) = ι θ := by
  have hG (x : M) (hx : a < f x) : 1 / 2 ≤ normGradSqFun g f x := by
    linarith [hR x hx, hham x]
  obtain ⟨X,hcpl,hXN,hm⟩ := exists_normalFlow_on_superlevel g hg f f.contMDiff hG
  exact exists_of_level_transport hham ha hc ι hι hlevel X hcpl hXN hm

omit [ConnectedSpace M] in
/-- On the smooth exterior of an orbifold, compact potential bands suffice to
construct the same normal chart. The metric of the exterior may be incomplete. -/
theorem exists_of_sphericalLevel_of_compact_bands
    (hham : ∀ x, metricScalarAt g x + normGradSqFun g f x = 1)
    {a c : ℝ} (ha : 0 < a + 1) (hc : a + 1 < c)
    (hK : ∀ b : ℝ, IsCompact (f ⁻¹' Icc a b)) (hR : ∀ x, a < f x → metricScalarAt g x < 1)
    (ι : S → M) (hι : IsSmoothEmbedding (𝓡 3) I₄ ∞ ι)
    (hlevel : range ι = {x | f x = c}) :
    ∃ C : NormalEndChart g f, C.start = a + 1 ∧ ∀ θ : S, C.chart (c • (θ : Euc 4)) = ι θ := by
  have hG (x : M) (hx : a < f x) : 0 < normGradSqFun g f x := by
    linarith [hR x hx, hham x]
  obtain ⟨X,hcpl,hXN,hm⟩ := exists_normalFlow_of_compact_bands g f f.contMDiff hK hG
  exact exists_of_level_transport hham ha hc ι hι hlevel X hcpl hXN hm

end BryantBlueprint.NormalEndChart
