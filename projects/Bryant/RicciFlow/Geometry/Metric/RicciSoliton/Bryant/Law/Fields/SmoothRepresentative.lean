/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DistributionalSolution
import DifferentialGeometry.Analysis.Calculus.CompactSupportSection
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative

/-! # Globalization and classical recovery for local smooth representatives -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local smooth realizations that agree almost everywhere glue as true smooth sections. -/
theorem smooth_representative_of_local [Nonempty M] (V : (x : M) → TangentSpace I₄ x)
    (hloc : ∀ x, ∃ (O : Set M) (S : Vec), IsOpen O ∧ x ∈ O ∧
      ∀ᵐ y ∂(μ).restrict O, S y = V y) : ∃ W : Vec, ∀ᵐ x ∂μ, W x = V x := by
  classical
  let _ : (μ).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  choose O S ho hx hS using hloc
  have hcompat (p q : M) (y : M) (hy : y ∈ O p ∩ O q) : S p y = S q y := by
    let W := S p - S q
    let n := vectorPairing g W W
    have hzero : (n : M → ℝ) =ᵐ[(μ).restrict (O p ∩ O q)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hS p),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hS q)] with z hz₁ hz₂
      change g.inner z (S p z - S q z) (S p z - S q z) = 0
      rw [hz₁, hz₂, sub_self, map_zero]
    have hh := (μ).eqOn_open_of_ae_eq hzero ((ho p).inter (ho q))
      n.contMDiff.continuous.continuousOn continuousOn_const hy
    by_contra he
    exact (g.pos y (W y) (sub_ne_zero.mpr he)).ne' hh
  let W := fun y => S y y
  have heq (p : M) : ∀ᶠ y in 𝓝 p, W y = S p y :=
    Filter.eventually_of_mem ((ho p).mem_nhds (hx p)) fun y hy => hcompat y p y ⟨hx y, hy⟩
  have hs : ContMDiff I₄ ((I₄).prod I₄) ∞ (T% W) := by
    intro x
    apply (S x).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [heq x] with y hy using congrArg (TotalSpace.mk y) hy
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover O ho
    (show (univ : Set M) ⊆ ⋃ x, O x from fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨⟨W, hs⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => (ae_restrict_iff' (ho (p n)).measurableSet).mp (hS (p n))]
    with y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hp (mem_univ y))
  exact (hcompat y (p n) y ⟨hx y, hn⟩).trans (hy n hn)

omit [SigmaCompactSpace M] in
theorem weightedVectorLaplacian_congr_locally (p : C^∞⟮I₄, M; ℝ⟯) (U V : Vec) {x : M}
    (he : ∀ᶠ y in 𝓝 x, U y = V y) :
    weightedVectorLaplacian g p U x = weightedVectorLaplacian g p V x := by
  let W := U + (-1 : ℝ) • V
  have hh : ∀ᶠ y in 𝓝 x, W y = (0 : TangentSpace I₄ y) := by
    filter_upwards [he] with y hy
    change U y + (-1 : ℝ) • V y = 0
    rw [hy, neg_one_smul, add_neg_cancel]
  have hz := weightedVectorLaplacianSection_zero g p W hh
  rw [weightedVectorLaplacianSection_apply, weightedVectorLaplacian_add_smul,
    neg_one_smul, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

/-- The vector drift Laplacian is formally self-adjoint against a compact test.
The field in the other slot may be noncompact. -/
theorem vector_drift_self_adjoint [Nonempty M] (V W : Vec) (hW : HasCompactSupport W) :
    (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
      ∫ x, Real.exp (f x) * g.inner x (weightedVectorLaplacian g (-f) V x) (W x) ∂μ := by
  classical
  obtain ⟨F⟩ := exists_measurableTangentFrame g
  obtain ⟨U, hU, he⟩ := V.exists_compactly_supported_eq_nhdsSet hW
  let asTest (S : Vec) (hs : HasCompactSupport S) : D :=
    ⟨S, tsupport S, hs, subset_univ _, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  let T := asTest U hU
  let S := asTest W hW
  let L := dirichletTestLaplacian g (-f) (Ω := univ)
  have hh : inner ℝ (F.valueL2 f T) (F.valueL2 f (L S)) =
      inner ℝ (F.valueL2 f (L T)) (F.valueL2 f S) := by
    rw [valueL2_testLaplacian, real_inner_comm (F.valueL2 f S) _, valueL2_testLaplacian,
      real_inner_comm (F.derivL2 f T) (F.derivL2 f S)]
  rw [F.inner_valueL2, F.inner_valueL2] at hh
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans
    (hh.trans (integral_congr_ae (.of_forall fun x => ?_)))
  · by_cases hx : x ∈ tsupport W
    · change Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) =
        Real.exp (f x) * g.inner x (U x) (weightedVectorLaplacianSection g (-f) W x)
      rw [weightedVectorLaplacianSection_apply]
      exact congrArg (fun v => Real.exp (f x) * g.inner x v (weightedVectorLaplacian g (-f) W x))
        (show ∀ᶠ y in 𝓝 x, U y = V y from (nhds_le_nhdsSet hx) he).self_of_nhds.symm
    · have hz := weightedVectorLaplacianSection_zero g (-f) W
        (Filter.eventually_of_mem ((isClosed_tsupport W).isOpen_compl.mem_nhds hx)
          (fun _ hy => image_eq_zero_of_notMem_tsupport hy))
      change Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) =
        Real.exp (f x) * g.inner x (U x) (weightedVectorLaplacianSection g (-f) W x)
      rw [← weightedVectorLaplacianSection_apply, hz, map_zero, map_zero]
  · change Real.exp (f x) * g.inner x (weightedVectorLaplacianSection g (-f) U x) (W x) = _
    rw [weightedVectorLaplacianSection_apply]
    change Real.exp (f x) * g.inner x (weightedVectorLaplacian g (-f) U x) (W x) =
      Real.exp (f x) * g.inner x (weightedVectorLaplacian g (-f) V x) (W x)
    by_cases hx : x ∈ tsupport W
    · rw [weightedVectorLaplacian_congr_locally (-f) U V ((nhds_le_nhdsSet hx) he)]
    · have hzero : W x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hx
      rw [hzero, map_zero, map_zero]

/-- Once a smooth representative is available, the global distributional equation
forces the classical vector drift equation at every point. -/
theorem pointwise_vector_equation_from_tests [Nonempty M] (V Q : Vec)
    (hweak : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q x) (W x) ∂μ) :
    ∀ x, weightedVectorLaplacian g (-f) V x = Q x := by
  let _ : (μ).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let L := weightedVectorLaplacianSection g (-f) V
  let P := L - Q
  intro x
  let b : SmoothBumpFunction I₄ x := Classical.choice inferInstance
  let W : dirichletTestFields (univ : Set M) := ⟨smoothSmul b b.contMDiff P,
    tsupport b, b.hasCompactSupport, subset_univ _, fun y hy => by
      change b y • P y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]⟩
  have hW := dirichletTestFields_hasCompactSupport W
  have H := (vector_drift_self_adjoint (f := f) (g := g) V W.val hW).symm.trans (hweak W.val hW)
  let E := fun y => Real.exp (f y) * g.inner y (P y) (W.val y)
  have he : Continuous E :=
    (Real.continuous_exp.comp f.contMDiff.continuous).mul
      (vectorPairing g P W.val).contMDiff.continuous
  have hi : Integrable E μ := weighted_pairing_integrable g f P W.val hW
  have hz : ∫ y, E y ∂μ = 0 := by
    have hdiff := sub_eq_zero.mpr H
    simp_rw [← weightedVectorLaplacianSection_apply g (-f) V] at hdiff
    change (∫ y, Real.exp (f y) * g.inner y (L y) (W.val y) ∂μ) -
      (∫ y, Real.exp (f y) * g.inner y (Q y) (W.val y) ∂μ) = 0 at hdiff
    rw [← integral_sub (weighted_pairing_integrable g f L W.val hW)
      (weighted_pairing_integrable g f Q W.val hW)] at hdiff
    convert hdiff using 1
    apply integral_congr_ae
    exact .of_forall fun y => by
      change Real.exp (f y) * g.inner y (L y-Q y) (W.val y) = _
      rw [map_sub, sub_apply, mul_sub]
  have hnon : 0 ≤ E := by
    intro y
    change 0 ≤ Real.exp (f y) * g.inner y (P y) (b y • P y)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg b.nonneg (metric_inner_self_nonneg g y _))
  have hglobal := (μ).eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hnon hi).mp hz)
    he continuous_const
  have hx := congrFun hglobal x
  change Real.exp (f x) * g.inner x (P x) (b x • P x) = 0 at hx
  rw [b.eq_one, one_smul] at hx
  have hPx : P x = 0 := by
    by_contra hn
    exact (mul_pos (Real.exp_pos _) (g.pos x (P x) hn)).ne' hx
  have hEq : L x = Q x := sub_eq_zero.mp hPx
  exact (weightedVectorLaplacianSection_apply g (-f) V x).symm.trans hEq

/-- A global distributional solution which is smooth solves the pointwise equation. -/
theorem NormalizedSmoothSoliton.pointwise_vector_equation_of_distributional
    (h : NormalizedSmoothSoliton g f) (V Q : Vec)
    (hweak : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q x) (W x) ∂μ) :
    ∀ x, weightedVectorLaplacian g (-f) V x = Q x := by
  let _ := h.1
  exact pointwise_vector_equation_from_tests V Q hweak

/-- A continuous norm bound holding almost everywhere for a smooth section holds
at every point of the manifold. -/
theorem smooth_norm_bound_of_ae (V : Vec) {b : M → ℝ} (hb : Continuous b)
    (hae : ∀ᵐ x ∂μ, Real.sqrt (g.inner x (V x) (V x)) ≤ b x) (x : M) :
    Real.sqrt (g.inner x (V x) (V x)) ≤ b x := by
  let _ : (μ).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let q := fun x => Real.sqrt (g.inner x (V x) (V x)) - b x
  have hq : Continuous q := (vectorPairing g V V).contMDiff.continuous.sqrt.sub hb
  have hmem : ∀ᵐ y ∂(μ).restrict univ, q y ∈ Iic 0 := by
    rw [Measure.restrict_univ]
    exact hae.mono fun _ hy => sub_nonpos.mpr hy
  exact sub_nonpos.mp (ContinuousOn.mapsTo_of_ae_mem_closed (μ) isOpen_univ isClosed_Iic
    hq.continuousOn hmem (mem_univ x))

end BryantBlueprint
