/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenFlatModel
import RicciFlow.Bamler.Structure.CentredFlatCoreLeavesProof
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxRicciFlat
import RicciFlow.Bamler.MetricFlow.SliceManifold

/-! # hLim general-`n` port, row 19: flat `ℝⁿ` in every universe

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX line 7146). Plan `the project notes`, §2 row 19.

Proves `flatModelGenStatement : FlatModelGenStatement.{u} n` for every `n`, the sibling of
`flatFourModelStatement` (`CentredFlatCoreLeavesProof.lean`). The model is `ULift.{u} ℝⁿ` with
the pulled-back Euclidean metric. The splitting map is `splitGen n`, the identification
`ℝ^{n-(n-2)} × ℝ^{n-2} ≅ ℝ^{n-(n-2)+(n-2)} ≅ ℝⁿ` by `Fin.append` and `euclideanCast`
(`Bamler/MetricFlow/SliceManifold.lean`); it replaces `splitPlane`
(`![z.1 0, z.1 1, z.2 0, z.2 1]`). Its inner product is the sum of the inner products of the
factors (`inner_splitGen`, from `Fin.sum_univ_add`), and its coordinate `⟨a + 2⟩` is the
second factor's coordinate `a` (`splitGen_apply_snd`).

`flatFourModelStatement_of_gen` recovers the n=4 statement through `flatModelGenStatement_four`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
open Bamler.MetricFlow.SliceManifold (euclideanCast)
universe u
namespace RicciFlow.Bamler.Structure

open DifferentialGeometry.Topology

attribute [local instance] uliftChartedSpace isManifold_ulift

/-! ## The splitting `ℝ^{n-(n-2)} × ℝ^{n-2} ≅ ℝⁿ` -/

section Split

variable (n : ℕ)

/-- The fiber and split dimensions add up to `n`. -/
theorem splitDimGen_eq : n - (n - 2) + (n - 2) = n := by omega

/-- `(a, b) ↦ Fin.append a b`, as a linear map to `ℝ^{n-(n-2)+(n-2)}`. -/
def appendLinearGen :
    (EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n - (n - 2) + (n - 2))) where
  toFun z := WithLp.toLp 2 (Fin.append z.1.ofLp z.2.ofLp)
  map_add' a b := by
    ext i
    induction i using Fin.addCases with
    | left j => simp [Fin.append_left]
    | right j => simp [Fin.append_right]
  map_smul' c a := by
    ext i
    induction i using Fin.addCases with
    | left j => simp [Fin.append_left]
    | right j => simp [Fin.append_right]

/-- **The splitting map** `ℝ^{n-(n-2)} × ℝ^{n-2} → ℝⁿ`: `Fin.append`, then the dimension cast
`euclideanCast`. The dimension-four form is `splitPlane`. -/
def splitGen :
    (EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) →L[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    (euclideanCast (splitDimGen_eq n)).toLinearEquiv.toLinearMap.comp (appendLinearGen n)
  cont := by
    have : ContinuousSMul ℝ
        (EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :=
      Prod.continuousSMul
    exact LinearMap.continuous_of_finiteDimensional _

theorem splitGen_apply
    (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    splitGen n z =
      euclideanCast (splitDimGen_eq n) (WithLp.toLp 2 (Fin.append z.1.ofLp z.2.ofLp)) :=
  rfl

/-- Coordinates of the dimension cast. -/
theorem euclideanCast_apply_coord {m k : ℕ} (h : m = k) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin k) : euclideanCast h x i = x (Fin.cast h.symm i) := by
  subst h
  rfl

/-- The inverse of `splitGen`. -/
def unsplitGen (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)) :=
  (WithLp.toLp 2 fun j => (euclideanCast (splitDimGen_eq n)).symm w (Fin.castAdd (n - 2) j),
    WithLp.toLp 2 fun j => (euclideanCast (splitDimGen_eq n)).symm w (Fin.natAdd (n - (n - 2)) j))

theorem unsplitGen_splitGen
    (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    unsplitGen n (splitGen n z) = z := by
  simp only [unsplitGen, splitGen_apply, LinearIsometryEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · ext j
    simp [Fin.append_left]
  · ext j
    simp [Fin.append_right]

theorem splitGen_unsplitGen (w : EuclideanSpace ℝ (Fin n)) :
    splitGen n (unsplitGen n w) = w := by
  have h : WithLp.toLp 2 (Fin.append (unsplitGen n w).1.ofLp (unsplitGen n w).2.ofLp) =
      (euclideanCast (splitDimGen_eq n)).symm w := by
    ext i
    induction i using Fin.addCases with
    | left j => simp [unsplitGen, Fin.append_left]
    | right j => simp [unsplitGen, Fin.append_right]
  rw [splitGen_apply, h, LinearIsometryEquiv.apply_symm_apply]

theorem splitGen_injective : Function.Injective (splitGen n) :=
  Function.LeftInverse.injective (unsplitGen_splitGen n)

/-- The coordinate `⟨a + 2⟩` of `splitGen z` is the coordinate `a` of the second factor. -/
theorem splitGen_apply_snd
    (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
    (a : Fin (n - 2)) : splitGen n z ⟨a.1 + 2, by omega⟩ = z.2 a := by
  rw [splitGen_apply, euclideanCast_apply_coord]
  have hc : (Fin.cast (splitDimGen_eq n).symm ⟨a.1 + 2, by omega⟩ :
      Fin (n - (n - 2) + (n - 2))) = Fin.natAdd (n - (n - 2)) a := by
    have := a.isLt
    ext
    change a.1 + 2 = n - (n - 2) + a.1
    omega
  rw [hc, PiLp.toLp_apply, Fin.append_right]

/-- **`splitGen` is an isometry for the Euclidean product inner product.** -/
theorem inner_splitGen
    (z z' : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    inner ℝ (splitGen n z) (splitGen n z') = inner ℝ z.1 z'.1 + inner ℝ z.2 z'.2 := by
  rw [splitGen_apply, splitGen_apply, LinearIsometryEquiv.inner_map_map]
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem inner_splitGen_snd (v w : EuclideanSpace ℝ (Fin (n - 2))) :
    inner ℝ (splitGen n (0, v)) (splitGen n (0, w)) = inner ℝ v w := by
  rw [inner_splitGen]
  simp

theorem inner_splitGen_fst_snd (v : EuclideanSpace ℝ (Fin (n - (n - 2))))
    (w : EuclideanSpace ℝ (Fin (n - 2))) :
    inner ℝ (splitGen n (v, 0)) (splitGen n (0, w)) = 0 := by
  rw [inner_splitGen]
  simp

end Split

/-! ## Flat `ℝⁿ` in every universe -/

section FlatModel

variable (n : ℕ)

/-- The charts of `ULift ℝⁿ` invert `ULift.down`. -/
theorem ulift_atlas_symm_gen {c : OpenPartialHomeomorph (ULift.{u} (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) (ULift.{u} (EuclideanSpace ℝ (Fin n)))) :
    (c.symm : EuclideanSpace ℝ (Fin n) → ULift.{u} (EuclideanSpace ℝ (Fin n))) = ULift.up := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ha' : a = (Homeomorph.ulift.{u} (X := EuclideanSpace ℝ (Fin n))).toOpenPartialHomeomorph :=
    ha
  have hb' : b = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) := hb
  subst ha' hb'
  rfl

/-- The Euclidean metric on `ULift ℝⁿ`. -/
def flatMetricGen : SmoothRiemannianMetric (𝓡 n) (ULift.{u} (EuclideanSpace ℝ (Fin n))) :=
  RicciFlow.Geometry.uliftMetric (DifferentialGeometry.euclideanMetric
    (E := EuclideanSpace ℝ (Fin n)))

theorem flatMetricGen_inner (x : ULift.{u} (EuclideanSpace ℝ (Fin n)))
    (v w : TangentSpace (𝓡 n) x) :
    (flatMetricGen n).inner x v w = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ v w := by
  rw [flatMetricGen, RicciFlow.Geometry.uliftMetric_inner]
  rfl

theorem flatMetricGen_edist (a c : ULift.{u} (EuclideanSpace ℝ (Fin n))) :
    riemannianEDistOf (flatMetricGen n) a c = edist a.down c.down := by
  rw [flatMetricGen, RicciFlow.Geometry.riemannianEDistOf_uliftMetric]
  exact DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric _ _

theorem flatMetricGen_rm (x : ULift.{u} (EuclideanSpace ℝ (Fin n))) :
    metricRm04At (flatMetricGen n) x = 0 :=
  RicciFlow.Geometry.Metric.metricRm04At_eq_zero_of_euclidean_pullback (flatMetricGen n)
    (uliftDiffeomorph (𝓡 n) (EuclideanSpace ℝ (Fin n))).symm rfl x

theorem flatMetricGen_ricci (x : ULift.{u} (EuclideanSpace ℝ (Fin n))) :
    metricRicciAt (flatMetricGen n) x = 0 := by
  refine metricRicciAt_eq_zero_of_basis_gen _ x (ContinuousLinearMap.id ℝ _) (fun _ _ h => h)
    (Module.finBasis ℝ _) fun l m => ?_
  rw [flatMetricGen, RicciFlow.Geometry.uliftMetric]
  exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_pullbackMetricCross _ _ x _ _).trans
    (DifferentialGeometry.Geometry.euclideanMetric_ricciTensor _ _ _)

/-- The splitting map `z ↦ ULift.up (splitGen n z)`. -/
def flatSplitGen (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    ULift.{u} (EuclideanSpace ℝ (Fin n)) :=
  ULift.up (splitGen n z)

theorem hasMFDerivAt_flatSplitGen
    (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
      (𝓡 n) (flatSplitGen.{u} n) z (splitGen n) := by
  have h : HasMFDerivAt (𝓡 n) (𝓡 n)
      (ULift.up : EuclideanSpace ℝ (Fin n) → ULift.{u} (EuclideanSpace ℝ (Fin n)))
      (splitGen n z) (ContinuousLinearMap.id ℝ _) :=
    hasMFDerivAt_ulift_up _ _ _
  exact (h.comp z ((splitGen n).hasMFDerivAt (x := z))).congr_mfderiv
    (ContinuousLinearMap.id_comp _)

theorem mfderiv_flatSplitGen
    (z : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n)
      (flatSplitGen.{u} n) z = splitGen n :=
  (hasMFDerivAt_flatSplitGen n z).mfderiv

theorem contMDiff_flatSplitGen :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n)
      ∞ (flatSplitGen.{u} n) := by
  have h : ContMDiff (𝓡 n) (𝓡 n) ∞
      (ULift.up : EuclideanSpace ℝ (Fin n) → ULift.{u} (EuclideanSpace ℝ (Fin n))) :=
    (uliftDiffeomorph (𝓡 n) (EuclideanSpace ℝ (Fin n))).contMDiff
  exact h.comp (splitGen n).contDiff.contMDiff

theorem isClosed_flatFiberGen (b : ULift.{u} (EuclideanSpace ℝ (Fin n))) :
    IsClosed {z : ULift.{u} (EuclideanSpace ℝ (Fin n)) |
      ∀ a, flatCoordinateGen n ULift.down a z = flatCoordinateGen n ULift.down a b} := by
  have hc : Continuous fun z : ULift.{u} (EuclideanSpace ℝ (Fin n)) =>
      fun a : Fin (n - 2) => flatCoordinateGen n ULift.down a z :=
    continuous_pi fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨a.1 + 2, by omega⟩ : Fin n)).continuous.comp
        continuous_uliftDown
  have h := isClosed_eq hc
    (continuous_const (y := fun a => flatCoordinateGen n ULift.down a b))
  simpa only [funext_iff] using h

theorem flat_fiber_complete_gen (b : ULift.{u} (EuclideanSpace ℝ (Fin n)))
    (x : ℕ → ULift.{u} (EuclideanSpace ℝ (Fin n)))
    (hx : ∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, flatCoordinateGen n ULift.down a z = flatCoordinateGen n ULift.down a b} b)
    (hC : ∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf (flatMetricGen n) (x i) (x j) < ENNReal.ofReal η) :
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, flatCoordinateGen n ULift.down a z = flatCoordinateGen n ULift.down a b} b,
      Tendsto x atTop (𝓝 xlim) := by
  have hcauchy : CauchySeq fun j => (x j).down := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    have h := hN m hm k hk
    rwa [flatMetricGen_edist, edist_lt_ofReal] at h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto x atTop (𝓝 (ULift.up y)) := (continuous_uliftUp.tendsto y).comp hy
  have hb : b ∈
      {z | ∀ a, flatCoordinateGen n ULift.down a z = flatCoordinateGen n ULift.down a b} :=
    fun a => rfl
  have hcl := (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hb))
      (closure_minimal (connectedComponentIn_subset _ _) (isClosed_flatFiberGen n b))
  exact ⟨_, hcl (mem_closure_of_tendsto hlim (Eventually.of_forall hx)), hlim⟩

/-- **Flat `ℝⁿ` in every universe** (TeX line 7146), for every dimension `n`. -/
theorem flatModelGenStatement : FlatModelGenStatement.{u} n := by
  refine ⟨{ carrier := ULift.{u} (EuclideanSpace ℝ (Fin n))
            metric := flatMetricGen n
            toEuclidean := ULift.down
            toEuclidean_smooth := (uliftDiffeomorph (𝓡 n) _).symm.contMDiff
            origin := ULift.up 0
            origin_spec := rfl
            atlas_symm := fun c hc z => by rw [ulift_atlas_symm_gen n hc]
            metric_coord := fun c hc => ?_
            ricci_flat := flatMetricGen_ricci n
            local_split := fun x => ?_
            fiber_complete := flat_fiber_complete_gen n
            fiber_curvature := fun b x _ z _ => ?_ }⟩
  · funext q
    simp only [limitMetricCoord]
    rw [ulift_atlas_symm_gen n hc, mfderiv_ulift_up]
    exact flatMetricGen_inner n _ _ _
  · refine ⟨univ, isOpen_univ, flatSplitGen n, (contMDiff_flatSplitGen n).contMDiffOn,
      fun z _ z' _ h => splitGen_injective n (congrArg ULift.down h), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have himg : flatSplitGen.{u} n '' univ = univ :=
        eq_univ_of_forall fun w => ⟨unsplitGen n w.down, mem_univ _,
          congrArg ULift.up (splitGen_unsplitGen n w.down)⟩
      rw [himg]
      exact isOpen_univ
    · exact ⟨unsplitGen n x.down, mem_univ _,
        congrArg ULift.up (splitGen_unsplitGen n x.down)⟩
    · intro z _
      rw [mfderiv_flatSplitGen]
      exact splitGen_injective n
    · intro z _ a
      exact splitGen_apply_snd n z a
    · intro z _ v w
      rw [mfderiv_flatSplitGen, flatMetricGen_inner, flatMetricGen_inner]
      exact ⟨inner_splitGen_snd n v.2 w.2, inner_splitGen_fst_snd n v.1 w.2⟩
    · intro z _ z' _ _ v w
      rw [mfderiv_flatSplitGen, mfderiv_flatSplitGen, flatMetricGen_inner, flatMetricGen_inner]
      rfl
  · rw [flatMetricGen_rm, (normSq0S_eq_zero_iff _ _ _ _).mpr rfl, Real.sqrt_zero]
    norm_num

/-- `FlatFourModelStatement` recovered from the Gen model at `n = 4`. -/
theorem flatFourModelStatement_of_gen : FlatFourModelStatement.{u} :=
  flatModelGenStatement_four.1 (flatModelGenStatement 4)

end FlatModel

end RicciFlow.Bamler.Structure
