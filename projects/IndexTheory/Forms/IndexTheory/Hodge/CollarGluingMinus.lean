import IndexTheory.Hodge.CollarModeSeries
import IndexTheory.Geometry.ProductNeckIsometricEnd
import IndexTheory.Hodge.CylindricalEndExtended

/-!
# Gluing a neck solution to the cylindrical end (`Ω⁻`)

Step K4 of the link `ind_heat = apsIndexEnd`. Let `K ⊆ M` have a product neck `c` near `∂K`, and let
`S : IsoElongation C g o` be the isometric elongation of `U = int K` by the cylindrical end `C`
(`ι ∘ e = c ∘ (id × neckReparam ε)`, the output of `exists_cylindricalEnd_interior_iso`). Only the inner half
`Y × (-ε, 0)` of the neck is used, so `M` may be `int K` itself: the K-side form `f` needs to be smooth only in
the interior.

* `MapPullAt`: pointwise pullback along a map that is an oriented isometry on an open set; it
  commutes with `d`, the Hodge stars, `δ` and the signature operator (`mapPullAt_dirac`), and
  transfers `Ω⁻` both ways (`minus_apply_of_mapPullAt`, `minus_apply_of_mapPullAt_rev`).
* `CylindricalEnd.endPush`: push of a product form supported in `u ≥ T` to `U`.
* Neck coefficients `nE`, `nO` of `f` on `(-3ε/4, 0)`: they are `cᵢ e^{λᵢ (t - s)}`
  (`neckCoef_exp`), and the APS condition (limits `t → 0⁻` vanish for `λ < 0`, `APSMinus`) kills
  the modes with `λ < 0` (`neckCoef_eq_zero`).
* The mode series `serW` with coefficients `cᵢ β(u) e^{-λᵢ u}`; it solves `D = 0` for `u > ε/64`
  and agrees with `e^*ι^*f` on `ε/64 < u < ε/8` (`serW_eq_model`).
* **The glued form** `glueF = ι^*f + push(ζ (W - e^*ι^*f))`: it equals `ι^*f` off
  `e(Y × [ε/8, ∞))` (`glueF_apply`) and lies in the extended `L²` kernel `C.extKernelMinus`
  (`glueF_mem_ext`) when `f ∈ Ω⁻`, `Df = 0` on `ι(U)` and `f` satisfies the APS condition.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section MapTransport

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric IM M}
  {oN : ManifoldOrientation IN N 4} {oM : ManifoldOrientation IM M 4}
  {φ : N → M} {L : ∀ q : N, TangentSpace IN q ≃L[ℝ] TangentSpace IM (φ q)}

variable (φ L) in
/-- The value of `w` at `q` is the pullback of the value of `α` at `φ q` along `L q`. -/
def MapPullAt {k : ℕ} (w : DifferentialForm IN N k) (α : DifferentialForm IM M k)
    (q : N) : Prop :=
  w q = (α (φ q)).compContinuousLinearMap (L q).toContinuousLinearMap

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem mapPullAt_pullback (hφ : ContMDiff IN IM ∞ φ)
    (hL : ∀ q v, L q v = mfderiv IN IM φ q v) {k : ℕ}
    (α : DifferentialForm IM M k) (q : N) :
    MapPullAt φ L (DifferentialForm.pullback φ hφ α) α q := by
  unfold MapPullAt
  rw [DifferentialForm.pullback_apply]
  congr 1
  ext v
  exact (hL q v).symm

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.add {k : ℕ} {w w' : DifferentialForm IN N k}
    {α α' : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q)
    (h2 : MapPullAt φ L w' α' q) : MapPullAt φ L (w + w') (α + α') q := by
  unfold MapPullAt at *
  rw [DifferentialForm.add_apply, DifferentialForm.add_apply, h1, h2]
  rfl

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.neg {k : ℕ} {w : DifferentialForm IN N k}
    {α : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (-w) (-α) q := by
  unfold MapPullAt at *
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, h1]
  rfl

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.eq_zero_of {k : ℕ} {w : DifferentialForm IN N k}
    {α : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q) (hα : α (φ q) = 0) :
    w q = 0 := by
  unfold MapPullAt at h1
  rw [h1, hα]
  rfl

section Stars

variable {q : N} (hiso : ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
  (hor : Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
include hiso hor

omit [BoundarylessManifold IN N] [BoundarylessManifold IM M] in
theorem MapPullAt.star0 {w : DifferentialForm IN N 0} {α : DifferentialForm IM M 0}
    (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (metricHodgeStarZeroForm4 gN oN w) (metricHodgeStarZeroForm4 gM oM α) q :=
  metricHodgeStarZeroForm4_naturalAt gM gN oM oN (L q) hiso hor α w h1

omit [BoundarylessManifold IN N] [BoundarylessManifold IM M] in
theorem MapPullAt.star1 {w : DifferentialForm IN N 1} {α : DifferentialForm IM M 1}
    (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (metricHodgeStarOneForm gN oN w) (metricHodgeStarOneForm gM oM α) q :=
  metricHodgeStarOneForm_naturalAt gM gN oM oN (L q) hiso hor α w h1

omit [BoundarylessManifold IN N] [BoundarylessManifold IM M] in
theorem MapPullAt.star2 {w : DifferentialForm IN N 2} {α : DifferentialForm IM M 2}
    (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (metricHodgeStarTwoForm gN oN w) (metricHodgeStarTwoForm gM oM α) q :=
  metricHodgeStarTwoForm_naturalAt gM gN oM oN (L q) hiso hor α w h1

omit [BoundarylessManifold IN N] [BoundarylessManifold IM M] in
theorem MapPullAt.star3 {w : DifferentialForm IN N 3} {α : DifferentialForm IM M 3}
    (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (metricHodgeStarThreeForm gN oN w) (metricHodgeStarThreeForm gM oM α) q :=
  metricHodgeStarThreeForm_naturalAt gM gN oM oN (L q) hiso hor α w h1

omit [BoundarylessManifold IN N] [BoundarylessManifold IM M] in
theorem MapPullAt.star4 {w : DifferentialForm IN N 4} {α : DifferentialForm IM M 4}
    (h1 : MapPullAt φ L w α q) :
    MapPullAt φ L (metricHodgeStarFourForm gN oN w) (metricHodgeStarFourForm gM oM α) q :=
  metricHodgeStarFourForm_naturalAt gM gN oM oN (L q) hiso hor α w h1

end Stars

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] in
/-- `d` preserves `MapPullAt` on an open set. -/
theorem mapPullAt_d (hφ : ContMDiff IN IM ∞ φ)
    (hL : ∀ q v, L q v = mfderiv IN IM φ q v) {W : Set N} (hW : IsOpen W) {k : ℕ}
    {w : DifferentialForm IN N k} {α : DifferentialForm IM M k}
    (h1 : ∀ q ∈ W, MapPullAt φ L w α q) {p : N} (hp : p ∈ W) :
    MapPullAt φ L (DifferentialForm.exteriorDerivative w) (DifferentialForm.exteriorDerivative α)
      p := by
  have hev : ∀ᶠ q in nhds p, w q = DifferentialForm.pullback φ hφ α q := by
    filter_upwards [hW.mem_nhds hp] with q hq
    exact (h1 q hq).trans (mapPullAt_pullback hφ hL α q).symm
  unfold MapPullAt
  rw [exteriorDerivative_apply_eq_of_eventually hev, ← DifferentialForm.exteriorDerivative_pullback]
  exact mapPullAt_pullback hφ hL _ p

section Codiff

variable (hφ : ContMDiff IN IM ∞ φ)
  (hL : ∀ q v, L q v = mfderiv IN IM φ q v) {W : Set N} (hW : IsOpen W)
  (hiso : ∀ q ∈ W, ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
  (hor : ∀ q ∈ W,
    Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
include hφ hL hW hiso hor

theorem mapPullAt_codiff1 {w : DifferentialForm IN N 1} {α : DifferentialForm IM M 1}
    (h1 : ∀ q ∈ W, MapPullAt φ L w α q) {p : N} (hp : p ∈ W) :
    MapPullAt φ L (metricCodifferentialOneForm gN oN w) (metricCodifferentialOneForm gM oM α) p := by
  rw [metricCodifferentialOneForm_apply, metricCodifferentialOneForm_apply]
  exact ((mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).star1 (hiso q hq) (hor q hq)) hp).star4
    (hiso p hp) (hor p hp)).neg

theorem mapPullAt_codiff2 {w : DifferentialForm IN N 2} {α : DifferentialForm IM M 2}
    (h1 : ∀ q ∈ W, MapPullAt φ L w α q) {p : N} (hp : p ∈ W) :
    MapPullAt φ L (metricCodifferentialTwoForm gN oN w) (metricCodifferentialTwoForm gM oM α) p := by
  rw [metricCodifferentialTwoForm_apply, metricCodifferentialTwoForm_apply]
  exact ((mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).star2 (hiso q hq) (hor q hq)) hp).star3
    (hiso p hp) (hor p hp)).neg

theorem mapPullAt_codiff3 {w : DifferentialForm IN N 3} {α : DifferentialForm IM M 3}
    (h1 : ∀ q ∈ W, MapPullAt φ L w α q) {p : N} (hp : p ∈ W) :
    MapPullAt φ L (metricCodifferentialThreeForm gN oN w) (metricCodifferentialThreeForm gM oM α)
      p := by
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialThreeForm_apply]
  exact ((mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).star3 (hiso q hq) (hor q hq)) hp).star2
    (hiso p hp) (hor p hp)).neg

theorem mapPullAt_codiff4 {w : DifferentialForm IN N 4} {α : DifferentialForm IM M 4}
    (h1 : ∀ q ∈ W, MapPullAt φ L w α q) {p : N} (hp : p ∈ W) :
    MapPullAt φ L (metricCodifferentialFourForm gN oN w) (metricCodifferentialFourForm gM oM α) p := by
  rw [metricCodifferentialFourForm_apply, metricCodifferentialFourForm_apply]
  exact ((mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).star4 (hiso q hq) (hor q hq)) hp).star1
    (hiso p hp) (hor p hp)).neg

/-- **The signature operator commutes with a map that is an oriented isometry on an open set**
`W`: if each component of `w` is the pullback of the corresponding component of `α` on `W`, then
the same holds for `Dw` and `Dα` on `W`. -/
theorem mapPullAt_dirac
    {w : DifferentialForm IN N 0 × DifferentialForm IN N 1 ×
      DifferentialForm IN N 2 × DifferentialForm IN N 3 × DifferentialForm IN N 4}
    {α : DifferentialForm IM M 0 × DifferentialForm IM M 1 ×
      DifferentialForm IM M 2 × DifferentialForm IM M 3 × DifferentialForm IM M 4}
    (h1 : ∀ q ∈ W, MapPullAt φ L w.1 α.1 q ∧ MapPullAt φ L w.2.1 α.2.1 q ∧
      MapPullAt φ L w.2.2.1 α.2.2.1 q ∧ MapPullAt φ L w.2.2.2.1 α.2.2.2.1 q ∧
      MapPullAt φ L w.2.2.2.2 α.2.2.2.2 q) {p : N} (hp : p ∈ W) :
    let Dw := (signatureComplex4 gN oN).dirac w
    let Dα := (signatureComplex4 gM oM).dirac α
    MapPullAt φ L Dw.1 Dα.1 p ∧ MapPullAt φ L Dw.2.1 Dα.2.1 p ∧
      MapPullAt φ L Dw.2.2.1 Dα.2.2.1 p ∧ MapPullAt φ L Dw.2.2.2.1 Dα.2.2.2.1 p ∧
      MapPullAt φ L Dw.2.2.2.2 Dα.2.2.2.2 p := by
  intro Dw Dα
  simp only [Dw, Dα, signatureComplex4_dirac_apply]
  exact ⟨mapPullAt_codiff1 hφ hL hW hiso hor (fun q hq => (h1 q hq).2.1) hp,
    (mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).1) hp).add
      (mapPullAt_codiff2 hφ hL hW hiso hor (fun q hq => (h1 q hq).2.2.1) hp),
    (mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).2.1) hp).add
      (mapPullAt_codiff3 hφ hL hW hiso hor (fun q hq => (h1 q hq).2.2.2.1) hp),
    (mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).2.2.1) hp).add
      (mapPullAt_codiff4 hφ hL hW hiso hor (fun q hq => (h1 q hq).2.2.2.2) hp),
    mapPullAt_d hφ hL hW (fun q hq => (h1 q hq).2.2.2.1) hp⟩

end Codiff

end MapTransport

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section EndPush

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

namespace CylindricalEnd

/-- The cut-off `1 - ψ_{T-2}` (zero off `e(Y × [T - 2, ∞))`, one on `e(Y × [T - 1, ∞))`). -/
def pushCut (C : CylindricalEnd U Y g o h oY) (T : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), U; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => 1 - C.endCutoff (T - 2) x, contMDiff_const.sub (C.contMDiff_endCutoff _)⟩

theorem pushCut_comp (C : CylindricalEnd U Y g o h oY) (T : ℝ) (p : Y × ℝ) :
    C.pushCut T (C.toFun p) = 1 - endRamp (p.2 - (T - 2)) := by
  show 1 - C.endCutoff (T - 2) (C.toFun p) = _
  rw [C.endCutoff_comp]

theorem tsupport_pushCut (C : CylindricalEnd U Y g o h oY) (T : ℝ) :
    tsupport (C.pushCut T) ⊆ (C.isLocalDiffeomorph.image : Set U) := by
  have hsub : tsupport (C.pushCut T) ⊆ C.toFun '' {p | T - 2 ≤ p.2} := by
    refine closure_minimal (fun x hx => ?_) (C.isClosed_image_Ici (T - 2))
    by_contra hn
    apply hx
    show 1 - C.endCutoff (T - 2) x = 0
    rw [C.endCutoff_eq_one (T - 2) hn, sub_self]
  refine hsub.trans ?_
  rintro _ ⟨p, -, rfl⟩
  show C.toFun p ∈ (C.isLocalDiffeomorph.image).1
  rw [C.isLocalDiffeomorph.image_coe]
  exact ⟨p, rfl⟩

/-- **Push of a product form supported in `u ≥ T` to `U`** along the end. -/
def endPush (C : CylindricalEnd U Y g o h oY) (T : ℝ) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k :=
  DeRham.cutoffForm _ C.isLocalDiffeomorph.image
    (DifferentialForm.pullback
      (DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
        C.isOpenEmbedding.injective).symm
      (DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
        C.isOpenEmbedding.injective).symm.contMDiff w)
    (C.pushCut T) (C.tsupport_pushCut T)

private theorem ep_key (C : CylindricalEnd U Y g o h oY) (p : Y × ℝ)
    (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
        C.isOpenEmbedding.injective).symm
      (DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
        C.isOpenEmbedding.injective p) (C.deriv p v) = v := by
  set d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
    C.isOpenEmbedding.injective
  have h1 : C.deriv p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) d p v := by
    rw [C.deriv_apply, ← DifferentialGeometry.mfderiv_subtypeVal_comp]
    rfl
  have hcomp := mfderiv_comp p (d.symm.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
  have hid : (d.symm ∘ d : Y × ℝ → Y × ℝ) = id := funext fun q => d.symm_apply_apply q
  rw [hid, mfderiv_id] at hcomp
  rw [h1]
  exact (congrArg (fun L => L v) hcomp).symm

/-- **The push is the pullback along the end**: `PullAt w (endPush w)` everywhere, when `w`
vanishes on `u < T`. -/
theorem pullAt_endPush (C : CylindricalEnd U Y g o h oY) (T : ℝ) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : ∀ q : Y × ℝ, q.2 < T → w q = 0)
    (p : Y × ℝ) : C.PullAt w (C.endPush T w) p := by
  set d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun C.isLocalDiffeomorph
    C.isOpenEmbedding.injective with hd
  have hmem : C.toFun p ∈ C.isLocalDiffeomorph.image := (d p).2
  have hdp : (⟨C.toFun p, hmem⟩ : C.isLocalDiffeomorph.image) = d p := rfl
  unfold PullAt endPush
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, DeRham.cutoffForm_apply,
    DeRham.extendByZero_of_mem _ _ hmem]
  erw [ContinuousAlternatingMap.smul_apply]
  rw [hdp]
  erw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [C.pushCut_comp]
  have hv : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) d.symm (d p)
      ((C.deriv p) (v i)) = v i := fun i => ep_key C p (v i)
  have h2 := d.symm_apply_apply p
  generalize hq : d.symm (d p) = q at *
  subst h2
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  by_cases hp : T - 1 ≤ q.2
  · rw [endRamp_of_one_le (by linarith), sub_zero, one_mul]
    congr 1
    funext i
    exact (hv i).symm
  · have h0 : w q = 0 := hw q (by linarith [not_le.mp hp])
    rw [h0]
    simp

/-- The push vanishes off `e(Y × [T, ∞))`. -/
theorem endPush_eq_zero_of (C : CylindricalEnd U Y g o h oY) (T : ℝ) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : ∀ q : Y × ℝ, q.2 < T → w q = 0)
    {x : U} (hx : x ∉ C.toFun '' {p | T ≤ p.2}) : C.endPush T w x = 0 := by
  unfold endPush
  rw [DeRham.cutoffForm_apply]
  by_cases hmem : x ∈ C.isLocalDiffeomorph.image
  · rw [DeRham.extendByZero_of_mem _ _ hmem, DifferentialForm.pullback_apply]
    set d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun
      C.isLocalDiffeomorph C.isOpenEmbedding.injective
    have hq : C.toFun (d.symm ⟨x, hmem⟩) = x :=
      DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage_symm_apply _ _ _ _
    have hlt : (d.symm ⟨x, hmem⟩).2 < T := by
      by_contra hn
      exact hx ⟨d.symm ⟨x, hmem⟩, not_lt.mp hn, hq⟩
    rw [hw _ hlt]
    ext v
    erw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp
  · have : x ∉ tsupport (C.pushCut T) := fun h => hmem (C.tsupport_pushCut T h)
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
    rfl

end CylindricalEnd

end EndPush

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section GlueTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A form multiplied by a smooth function. -/
def smulFun (χ : C^∞⟮I, N; 𝓘(ℝ), ℝ⟯) {k : ℕ} (w : DifferentialForm I N k) :
    DifferentialForm I N k :=
  DeRham.cutoffForm _ ⊤ (DeRham.restrictOpens _ ⊤ k w) χ (by simp)

theorem smulFun_apply (χ : C^∞⟮I, N; 𝓘(ℝ), ℝ⟯) {k : ℕ} (w : DifferentialForm I N k)
    (x : N) : smulFun χ w x = χ x • w x := by
  unfold smulFun
  rw [DeRham.cutoffForm_apply, DeRham.extendByZero_of_mem _ _ (show x ∈ (⊤ : TopologicalSpace.Opens N)
    from trivial), DeRham.restrictOpens_apply]
  rfl

end GlueTools

namespace Collar

section TangentialVanishing

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
private theorem tv_slice_zero (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  have hz := slice_smul t 0 (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
  rwa [zero_smul, zero_smul] at hz

omit [T2Space Y] in
private theorem tv_normal_zero {k : ℕ} :
    normal (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) = 0 := by
  apply ContMDiffSection.ext
  intro p
  ext v
  rw [normal_apply]
  rfl

omit [T2Space Y] in
private theorem tv_apply_zero {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (t : ℝ) (h1 : slice t w = 0) (h2 : slice t (normal w) = 0) (y : Y) : w (y, t) = 0 :=
  apply_eq_of_slice_normal w 0 y t (by rw [h1, tv_slice_zero]) (by
    rw [h2, tv_normal_zero, tv_slice_zero])

omit [T2Space Y] in
private theorem tv_apply_zero0 (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (t : ℝ) (h1 : slice t w = 0) (y : Y) : w (y, t) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![] := funext fun i => Fin.elim0 i
  rw [hv, ← slice_apply_empty, h1]
  rfl

/-- **`Ω⁻` vanishes on a slice if its tangential slices do.** -/
theorem minus_apply_eq_zero_of_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus) (t : ℝ)
    (h0 : slice t ψ.1 = 0) (h1 : slice t ψ.2.1 = 0) (h2 : slice t ψ.2.2.1 = 0)
    (h3 : slice t ψ.2.2.2.1 = 0) (y : Y) :
    ψ.1 (y, t) = 0 ∧ ψ.2.1 (y, t) = 0 ∧ ψ.2.2.1 (y, t) = 0 ∧ ψ.2.2.2.1 (y, t) = 0 ∧
      ψ.2.2.2.2 (y, t) = 0 := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  simp only at h0 h1 h2 h3 ⊢
  -- normal slices from the star relations
  have nf : slice t (normal f) = 0 := by
    have : slice t a = metricHodgeStar3Three h o (slice t (normal f)) := by
      rw [← slice_hodgeStarFourForm_product, ← neg_neg a, ← hA, neg_neg]
    rw [h0] at this
    have h' := congrArg (metricHodgeStar3Zero h o) this
    rw [map_zero, metricHodgeStar3Zero_three] at h'
    exact h'.symm
  have ne : slice t (normal e) = 0 := by
    have hb' : slice t b = -metricHodgeStar3Two h o (slice t (normal e)) := by
      rw [← slice_hodgeStarThreeForm_product, ← slice_neg, hB, neg_neg]
    rw [h1] at hb'
    have h'' := neg_eq_zero.mp hb'.symm
    have h' := congrArg (metricHodgeStar3One h o) h''
    rw [map_zero, metricHodgeStar3One_two] at h'
    exact h'
  have nc : slice t (normal c) = 0 := by
    have hc' : slice t c = -metricHodgeStar3One h o (slice t (normal c)) := by
      rw [← slice_hodgeStarTwoForm_product, ← slice_neg, hC, neg_neg]
    rw [h2] at hc'
    have h'' := neg_eq_zero.mp hc'.symm
    have h' := congrArg (metricHodgeStar3Two h o) h''
    rw [map_zero, metricHodgeStar3Two_one] at h'
    exact h'
  have nb : slice t (normal b) = 0 := by
    have he' : slice t e = metricHodgeStar3Zero h o (slice t (normal b)) := by
      rw [← slice_hodgeStarOneForm_product, ← neg_neg e, ← hD, neg_neg]
    rw [h3] at he'
    have h' := congrArg (metricHodgeStar3Three h o) he'
    rw [map_zero, metricHodgeStar3Three_zero] at h'
    exact h'.symm
  exact ⟨tv_apply_zero0 a t h0 y, tv_apply_zero b t h1 nb y, tv_apply_zero c t h2 nc y,
    tv_apply_zero e t h3 ne y, tv_apply_zero f t (slice_eq_zero_of_four f t) nf y⟩

end TangentialVanishing

end Collar

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section IsoElongationDef

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **An isometric elongation** of a product-neck domain: the cylindrical end `C` on `U = int K`,
the local isometry `ι : U → M` (off the end region), and the neck `c` with
`ι ∘ e = c ∘ (id × neckReparam ε)`. (The output of `exists_cylindricalEnd_interior_iso`.) Only the inner half
`Y × (-ε, 0)` of the neck is used, so `M` may be `int K` itself (forms need only be smooth in the interior). -/
structure IsoElongation (C : CylindricalEnd U Y ĝ oU h oY)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4) where
  ι : U → M
  smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ι
  L : ∀ x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ]
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ι x)
  L_apply : ∀ x v, L x v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ι x v
  orient : ∀ x, Orientation.map (Fin 4) (L x).toLinearEquiv (oU.orientation x) =
    o.orientation (ι x)
  ε : ℝ
  ε_pos : 0 < ε
  isom : ∀ x, x ∉ C.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w,
    g.inner (ι x) (L x v) (L x w) = ĝ.inner x v w
  c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Y × ℝ) M ∞
  src : Set.univ ×ˢ Set.Ioo (-ε) 0 ⊆ c.source
  neck : IsometricNeckOn c h oY g o (Set.univ ×ˢ Set.Ioo (-ε) 0)
  comp : ∀ p, ι (C.toFun p) = c (p.1, neckReparam ε p.2)
  comp_deriv : ∀ p (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p),
    L (C.toFun p) (C.deriv p v) = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c
      (p.1, neckReparam ε p.2) (v.1, neckReparamDeriv ε p.2 * v.2)

end IsoElongationDef

section IsoElongationWindow

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

namespace IsoElongation

/-- The composite `Φ = ι ∘ e : Y × ℝ → M`. -/
def Φ (S : IsoElongation C g o) (p : Y × ℝ) : M := S.ι (C.toFun p)

/-- Its differential `dι ∘ de`. -/
def LΦ (S : IsoElongation C g o) (p : Y × ℝ) :
    TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (S.Φ p) :=
  (C.deriv p).trans (S.L (C.toFun p))

theorem contMDiff_Φ (S : IsoElongation C g o) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ S.Φ :=
  S.smooth.comp C.contMDiff

theorem LΦ_apply (S : IsoElongation C g o) (p : Y × ℝ) (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    S.LΦ p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.Φ p v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.ι
      (C.toFun p) := (S.smooth _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun p :=
    (C.contMDiff p).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p h1 h2
  show S.L (C.toFun p) (C.deriv p v) = _
  rw [S.L_apply, C.deriv_apply]
  exact (congrArg (fun L => L v) hc).symm

theorem LΦ_eq_neck (S : IsoElongation C g o) {p : Y × ℝ} (hp1 : -(S.ε / 8) < p.2)
    (hp2 : p.2 < S.ε / 8) (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    S.LΦ p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.c
      (p.1, neckReparam S.ε p.2) v := by
  show S.L (C.toFun p) (C.deriv p v) = _
  rw [S.comp_deriv, neckReparamDeriv_eq_one S.ε_pos hp1 hp2, one_mul]
  rfl

theorem mem_neck (S : IsoElongation C g o) (p : Y × ℝ) :
    (p.1, neckReparam S.ε p.2) ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ)) :=
  ⟨Set.mem_univ _, neckReparam_mem S.ε_pos p.2⟩

/-- `Φ` is an isometry from `h + du²` on the window `|u| < ε/8`. -/
theorem iso_Φ (S : IsoElongation C g o) {p : Y × ℝ} (hp1 : -(S.ε / 8) < p.2)
    (hp2 : p.2 < S.ε / 8) (v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    g.inner (S.Φ p) (S.LΦ p v) (S.LΦ p w) = (productMetric h).inner p v w := by
  rw [S.LΦ_eq_neck hp1 hp2, S.LΦ_eq_neck hp1 hp2]
  have hq := S.neck.iso _ (S.mem_neck p) v w
  have hc : S.Φ p = S.c (p.1, neckReparam S.ε p.2) := S.comp p
  rw [hc]
  refine hq.trans ?_
  exact (productMetric_inner h _ _ _).trans (productMetric_inner h p v w).symm

/-- `Φ` preserves orientations on the window. -/
theorem orient_Φ (S : IsoElongation C g o) {p : Y × ℝ} (hp1 : -(S.ε / 8) < p.2)
    (hp2 : p.2 < S.ε / 8) :
    Orientation.map (Fin 4) (S.LΦ p).toLinearEquiv
      ((timeFirstOrientation h oY).orientation p) = o.orientation (S.Φ p) := by
  have hmem := S.src (S.mem_neck p)
  have hor := S.neck.orient _ hmem (S.mem_neck p)
  have hL : (S.LΦ p).toLinearEquiv =
      ((S.c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        hmem).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    ext v
    exact S.LΦ_eq_neck hp1 hp2 v
  have ht := timeFirstOrientation_map_timeScale h oY p (neckReparam S.ε p.2) one_pos
    (LinearEquiv.refl ℝ _) fun v => by simp
  have ht' : (timeFirstOrientation h oY).orientation p =
      (timeFirstOrientation h oY).orientation (p.1, neckReparam S.ε p.2) := by
    rw [Orientation.map_refl] at ht
    exact ht
  have e1 := congrArg (fun L => Orientation.map (Fin 4) L
    ((timeFirstOrientation h oY).orientation p)) hL
  have e2 := congrArg (Orientation.map (Fin 4)
    ((S.c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        hmem).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv) ht'
  have e3 : o.orientation (S.c (p.1, neckReparam S.ε p.2)) = o.orientation (S.Φ p) := by
    unfold IsoElongation.Φ
    rw [S.comp p]
  exact e1.trans (e2.trans (hor.trans e3))

end IsoElongation

end IsoElongationWindow

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section PullbackTuples

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- Componentwise pullback of a tuple of forms. -/
def pullbackT (φ : N → M) (hφ : ContMDiff IN IM ∞ φ)
    (α : DifferentialForm IM M 0 × DifferentialForm IM M 1 × DifferentialForm IM M 2 ×
      DifferentialForm IM M 3 × DifferentialForm IM M 4) :
    DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4 :=
  (DifferentialForm.pullback φ hφ α.1, DifferentialForm.pullback φ hφ α.2.1,
    DifferentialForm.pullback φ hφ α.2.2.1, DifferentialForm.pullback φ hφ α.2.2.2.1,
    DifferentialForm.pullback φ hφ α.2.2.2.2)

end PullbackTuples

section ModelOfK

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

/-- The pullback `ι^*f` to `U`. -/
def pullU (S : IsoElongation C g o) (f : TupM) :
    DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4 :=
  pullbackT S.ι S.smooth f

/-- The model `e^* ι^* f` on `Y × ℝ`. -/
def model (S : IsoElongation C g o) (f : TupM) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  pullbackT C.toFun C.contMDiff (S.pullU f)

theorem mapPullAt_pullU (S : IsoElongation C g o) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) (x : U) :
    MapPullAt S.ι S.L (DifferentialForm.pullback S.ι S.smooth α) α x :=
  mapPullAt_pullback S.smooth S.L_apply α x

theorem mapPullAt_model (S : IsoElongation C g o) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) (q : Y × ℝ) :
    MapPullAt S.Φ S.LΦ (DifferentialForm.pullback C.toFun C.contMDiff
      (DifferentialForm.pullback S.ι S.smooth α)) α q := by
  unfold MapPullAt
  rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.ι (C.toFun q)
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun q (v i)) =
    S.L (C.toFun q) (C.deriv q (v i))
  rw [S.L_apply, C.deriv_apply]

/-- **On the window `|u| < ε/8`, the model solves `D = 0`** if `f` does on `ι(U)`. -/
theorem model_dirac_window (S : IsoElongation C g o) {f : TupM}
    (hDf : ∀ x : U, ((signatureComplex4 g o).dirac f).1 (S.ι x) = 0 ∧
      ((signatureComplex4 g o).dirac f).2.1 (S.ι x) = 0 ∧
      ((signatureComplex4 g o).dirac f).2.2.1 (S.ι x) = 0 ∧
      ((signatureComplex4 g o).dirac f).2.2.2.1 (S.ι x) = 0 ∧
      ((signatureComplex4 g o).dirac f).2.2.2.2 (S.ι x) = 0)
    {p : Y × ℝ} (hp1 : -(S.ε / 8) < p.2) (hp2 : p.2 < S.ε / 8) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac (S.model f)
    D.1 p = 0 ∧ D.2.1 p = 0 ∧ D.2.2.1 p = 0 ∧ D.2.2.2.1 p = 0 ∧ D.2.2.2.2 p = 0 := by
  have hW : IsOpen {q : Y × ℝ | -(S.ε / 8) < q.2 ∧ q.2 < S.ε / 8} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hm := mapPullAt_dirac (gN := productMetric h) (oN := timeFirstOrientation h oY)
    (gM := g) (oM := o) S.contMDiff_Φ S.LΦ_apply hW (fun q hq => S.iso_Φ hq.1 hq.2)
    (fun q hq => S.orient_Φ hq.1 hq.2) (w := S.model f) (α := f)
    (fun q _ => ⟨S.mapPullAt_model _ q, S.mapPullAt_model _ q, S.mapPullAt_model _ q,
      S.mapPullAt_model _ q, S.mapPullAt_model _ q⟩) (p := p) ⟨hp1, hp2⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hm
  obtain ⟨z0, z1, z2, z3, z4⟩ := hDf (C.toFun p)
  exact ⟨h0.eq_zero_of z0, h1.eq_zero_of z1, h2.eq_zero_of z2, h3.eq_zero_of z3,
    h4.eq_zero_of z4⟩

end IsoElongation

end ModelOfK

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section MapPullTau

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric IM M}
  {oN : ManifoldOrientation IN N 4} {oM : ManifoldOrientation IM M 4}
  {φ : N → M} {L : ∀ q : N, TangentSpace IN q ≃L[ℝ] TangentSpace IM (φ q)}

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.unique {k : ℕ} {w w' : DifferentialForm IN N k} {α : DifferentialForm IM M k}
    {q : N} (h1 : MapPullAt φ L w α q) (h2 : MapPullAt φ L w' α q) : w q = w' q :=
  h1.trans h2.symm

/-- **`Ω⁻` transfers pointwise** along a map that is an oriented isometry at `q`. -/
theorem minus_apply_of_mapPullAt {q : N}
    (hiso : ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
    (hor : Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
    {w : DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4}
    {α : DifferentialForm IM M 0 × DifferentialForm IM M 1 × DifferentialForm IM M 2 ×
      DifferentialForm IM M 3 × DifferentialForm IM M 4}
    (h1 : MapPullAt φ L w.1 α.1 q ∧ MapPullAt φ L w.2.1 α.2.1 q ∧
      MapPullAt φ L w.2.2.1 α.2.2.1 q ∧ MapPullAt φ L w.2.2.2.1 α.2.2.2.1 q ∧
      MapPullAt φ L w.2.2.2.2 α.2.2.2.2 q)
    (hα : α ∈ (signatureComplex4 gM oM).minus) :
    let T := (signatureComplex4 gN oN).tau w
    T.1 q = (-w).1 q ∧ T.2.1 q = (-w).2.1 q ∧ T.2.2.1 q = (-w).2.2.1 q ∧
      T.2.2.2.1 q = (-w).2.2.2.1 q ∧ T.2.2.2.2 q = (-w).2.2.2.2 q := by
  intro T
  have hτ : (signatureComplex4 gM oM).tau α = -α := (signatureComplex4 gM oM).mem_minus.mp hα
  obtain ⟨a0, a1, a2, a3, a4⟩ := h1
  have e0 := congrArg Prod.fst hτ
  have e1 := congrArg (fun x => x.2.1) hτ
  have e2 := congrArg (fun x => x.2.2.1) hτ
  have e3 := congrArg (fun x => x.2.2.2.1) hτ
  have e4 := congrArg (fun x => x.2.2.2.2) hτ
  simp only [StarComplex4.Data.tau_apply, Prod.fst_neg, Prod.snd_neg] at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have t := (a4.star4 hiso hor).neg
    show (-metricHodgeStarFourForm gN oN w.2.2.2.2) q = (-w.1) q
    have t' : MapPullAt φ L (-metricHodgeStarFourForm gN oN w.2.2.2.2) (-α.1) q := by
      have := t
      rw [show -metricHodgeStarFourForm gM oM α.2.2.2.2 = -α.1 from e0] at this
      exact this
    exact t'.unique a0.neg
  · have t := a3.star3 hiso hor
    show metricHodgeStarThreeForm gN oN w.2.2.2.1 q = (-w.2.1) q
    have t' : MapPullAt φ L (metricHodgeStarThreeForm gN oN w.2.2.2.1) (-α.2.1) q := by
      have := t
      rw [show metricHodgeStarThreeForm gM oM α.2.2.2.1 = -α.2.1 from e1] at this
      exact this
    exact t'.unique a1.neg
  · have t := a2.star2 hiso hor
    show metricHodgeStarTwoForm gN oN w.2.2.1 q = (-w.2.2.1) q
    have t' : MapPullAt φ L (metricHodgeStarTwoForm gN oN w.2.2.1) (-α.2.2.1) q := by
      have := t
      rw [show metricHodgeStarTwoForm gM oM α.2.2.1 = -α.2.2.1 from e2] at this
      exact this
    exact t'.unique a2.neg
  · have t := (a1.star1 hiso hor).neg
    show (-metricHodgeStarOneForm gN oN w.2.1) q = (-w.2.2.2.1) q
    have t' : MapPullAt φ L (-metricHodgeStarOneForm gN oN w.2.1) (-α.2.2.2.1) q := by
      have := t
      rw [show -metricHodgeStarOneForm gM oM α.2.1 = -α.2.2.2.1 from e3] at this
      exact this
    exact t'.unique a3.neg
  · have t := (a0.star0 hiso hor).neg
    show (-metricHodgeStarZeroForm4 gN oN w.1) q = (-w.2.2.2.2) q
    have t' : MapPullAt φ L (-metricHodgeStarZeroForm4 gN oN w.1) (-α.2.2.2.2) q := by
      have := t
      rw [show -metricHodgeStarZeroForm4 gM oM α.1 = -α.2.2.2.2 from e4] at this
      exact this
    exact t'.unique a4.neg

end MapPullTau

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section NeckCutoff

/-- The profile `β₀ = 1` on `[-3ε/4, -δ]`, `0` for `t ≤ -7ε/8` and for `t ≥ -δ/2`. -/
def neckCutProfile (ε δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 7 * ε / 8) / (ε / 8)) *
    Real.smoothTransition ((-(δ / 2) - t) / (δ / 2))

theorem contDiff_neckCutProfile (ε δ : ℝ) : ContDiff ℝ ∞ (neckCutProfile ε δ) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.add contDiff_const).div_const _)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))

theorem neckCutProfile_eq_one {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht1 : -(3 * ε / 4) ≤ t)
    (ht2 : t ≤ -δ) : neckCutProfile ε δ t = 1 := by
  have ha : 0 < ε / 8 := by positivity
  have hb : 0 < δ / 2 := by positivity
  unfold neckCutProfile
  rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hb).mpr (by linarith)), one_mul]

theorem neckCutProfile_eq_zero {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (ht : t ≤ -(7 * ε / 8) ∨ -(δ / 2) ≤ t) : neckCutProfile ε δ t = 0 := by
  have ha : 0 < ε / 8 := by positivity
  have hb : 0 < δ / 2 := by positivity
  unfold neckCutProfile
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (show (t + 7 * ε / 8) / (ε / 8) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show (-(δ / 2) - t) / (δ / 2) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le), mul_zero]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The collar cut-off `χ₀(y, t) = β₀(t)`, supported in the inner half `t < 0` of the neck. -/
def neckCut (ε δ : ℝ) : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p => neckCutProfile ε δ p.2, (contDiff_neckCutProfile ε δ).contMDiff.comp contMDiff_snd⟩

omit [IsManifold (𝓡 3) ∞ Y] in
theorem neckCut_apply (ε δ : ℝ) (p : Y × ℝ) : neckCut ε δ p = neckCutProfile ε δ p.2 := rfl

omit [IsManifold (𝓡 3) ∞ Y] in
theorem tsupport_neckCut {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    tsupport (neckCut (Y := Y) ε δ) ⊆ Set.univ ×ˢ Set.Ioo (-ε) 0 := by
  have hcl : IsClosed {p : Y × ℝ | -(7 * ε / 8) ≤ p.2 ∧ p.2 ≤ -(δ / 2)} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hsub : tsupport (neckCut (Y := Y) ε δ) ⊆
      {p : Y × ℝ | -(7 * ε / 8) ≤ p.2 ∧ p.2 ≤ -(δ / 2)} := by
    refine closure_minimal (fun p hp => ?_) hcl
    by_contra hn
    apply hp
    refine neckCutProfile_eq_zero hε hδ ?_
    by_cases h1 : -(7 * ε / 8) ≤ p.2
    · exact Or.inr (le_of_lt (not_le.mp fun h2 => hn ⟨h1, h2⟩))
    · exact Or.inl (le_of_lt (not_le.mp h1))
  intro p hp
  have h1 := hsub hp
  exact ⟨Set.mem_univ _, by linarith [h1.1], by linarith [h1.2]⟩

end NeckCutoff

section NeckCoefficients

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

omit [CompactSpace Y] in
theorem tsupport_cut_src (S : IsoElongation C g o) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (neckCut (Y := Y) S.ε δ) ⊆ S.c.source :=
  (tsupport_neckCut S.ε_pos hδ).trans S.src

omit [CompactSpace Y] in
/-- **Slices of the model are neck slices**: `(e^*ι^*α)|_u = (χ₀ c^*α)|_{φ(u)}` where
`χ₀ = 1`. -/
theorem slice_model_eq (S : IsoElongation C g o) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) {u δ : ℝ} (hδ : 0 < δ)
    (hu1 : -(3 * S.ε / 4) ≤ neckReparam S.ε u) (hu2 : neckReparam S.ε u ≤ -δ) :
    slice u (DifferentialForm.pullback C.toFun C.contMDiff
      (DifferentialForm.pullback S.ι S.smooth α)) =
      slice (neckReparam S.ε u) (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α) := by
  apply ContMDiffSection.ext
  intro y
  ext w
  have e := S.mapPullAt_model α (y, u)
  unfold MapPullAt at e
  rw [slice_apply_apply, slice_apply_apply, e,
    collarPull_apply_of_mem S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α
      (S.src (S.mem_neck (y, u))), neckCut_apply, neckCutProfile_eq_one S.ε_pos hδ hu1 hu2,
    one_smul]
  have hv : ∀ i, S.LΦ (y, u) ((w i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.c (y, neckReparam S.ε u)
        ((w i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) := by
    intro i
    show S.L (C.toFun (y, u)) (C.deriv (y, u) _) = _
    refine (S.comp_deriv (y, u) ((w i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))).trans ?_
    simp only [mul_zero]
    rfl
  have hcomp := congrArg (fun x : M => (α x : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
    (fun i => mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.c
      (y, neckReparam S.ε u) ((w i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)))) (S.comp (y, u))
  refine Eq.trans ?_ hcomp
  show (α (S.Φ (y, u)) : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
      (fun i => S.LΦ (y, u) ((w i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))) = _
  simp only [hv]
  rfl

end IsoElongation

end NeckCoefficients

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section NeckModeData

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

/-- The even neck coefficients of `f` at `t < 0` (cut-off `1` near the slice; `0` for `t ≥ 0`). -/
def nE (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  if ht : t < 0 then
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (neckEvenSlices S.c (neckCut S.ε (-t / 2))
      (S.tsupport_cut_src (by linarith : (0 : ℝ) < -t / 2)) f t))
  else 0

/-- The odd neck coefficients of `f` at `t < 0`. -/
def nO (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  if ht : t < 0 then
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (neckOddSlices S.c h oY (neckCut S.ε (-t / 2))
      (S.tsupport_cut_src (by linarith : (0 : ℝ) < -t / 2)) f t))
  else 0

omit [CompactSpace Y] in
private theorem nc_slice {k : ℕ} (S : IsoElongation C g o)
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) {δ δ' t : ℝ} (hδ : 0 < δ)
    (hδ' : 0 < δ') (ht : t ≤ -δ) (ht' : t ≤ -δ') :
    slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α) =
      slice t (collarPull S.c (neckCut S.ε δ') (S.tsupport_cut_src hδ') α) := by
  apply ContMDiffSection.ext
  intro y
  ext w
  rw [slice_apply_apply, slice_apply_apply]
  have e : collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α (y, t) =
      collarPull S.c (neckCut S.ε δ') (S.tsupport_cut_src hδ') α (y, t) := by
    change neckCut S.ε δ (y, t) • DeRham.extendByZero _ (neckRestrPull S.c α) (y, t) =
      neckCut S.ε δ' (y, t) • DeRham.extendByZero _ (neckRestrPull S.c α) (y, t)
    have h1 : neckCut (Y := Y) S.ε δ (y, t) = neckCut S.ε δ' (y, t) := by
      rw [neckCut_apply, neckCut_apply]
      unfold neckCutProfile
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity : (0 : ℝ) < δ / 2)).mpr
        (by simp only; linarith)),
        Real.smoothTransition.one_of_one_le ((one_le_div (by positivity : (0 : ℝ) < δ' / 2)).mpr
        (by simp only; linarith))]
    rw [h1]
  rw [e]

/-- The even neck coefficient with any cut-off `χ_δ` equal to `1` at the slice. -/
theorem nE_eq (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) {δ t : ℝ}
    (hδ : 0 < δ) (ht : t ≤ -δ) :
    S.nE f i t = inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (neckEvenSlices S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f t)) := by
  have ht0 : t < 0 := by linarith
  unfold nE
  rw [dite_eq_left ht0]
  unfold neckEvenSlices
  rw [nc_slice S f.1 (by linarith : (0 : ℝ) < -t / 2) hδ (by linarith) ht,
    nc_slice S f.2.2.1 (by linarith : (0 : ℝ) < -t / 2) hδ (by linarith) ht]

theorem nO_eq (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) {δ t : ℝ}
    (hδ : 0 < δ) (ht : t ≤ -δ) :
    S.nO f i t = inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (neckOddSlices S.c h oY (neckCut S.ε δ) (S.tsupport_cut_src hδ) f t)) := by
  have ht0 : t < 0 := by linarith
  unfold nO
  rw [dite_eq_left ht0]
  unfold neckOddSlices
  rw [nc_slice S f.2.1 (by linarith : (0 : ℝ) < -t / 2) hδ (by linarith) ht,
    nc_slice S f.2.2.2.1 (by linarith : (0 : ℝ) < -t / 2) hδ (by linarith) ht]

/-- The hypothesis "`Df = 0` on `ι(U)`". -/
def DiracZeroOn (S : IsoElongation C g o) (f : TupM) : Prop :=
  ∀ x : U, ((signatureComplex4 g o).dirac f).1 (S.ι x) = 0 ∧
    ((signatureComplex4 g o).dirac f).2.1 (S.ι x) = 0 ∧
    ((signatureComplex4 g o).dirac f).2.2.1 (S.ι x) = 0 ∧
    ((signatureComplex4 g o).dirac f).2.2.2.1 (S.ι x) = 0 ∧
    ((signatureComplex4 g o).dirac f).2.2.2.2 (S.ι x) = 0

/-- **The neck mode equation for `Ω⁻`** on `(-3ε/4, 0)`. -/
theorem neckCoef_exp (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (i : evenSigIdx h oY)
    {s t : ℝ} (hs : s ∈ Set.Ioo (-(3 * S.ε / 4)) 0) (ht : t ∈ Set.Ioo (-(3 * S.ε / 4)) 0) :
    S.nE f i t = S.nE f i s * Real.exp (-1 * evenSigEigenvalue h oY i * (t - s)) ∧
      S.nO f i t = S.nO f i s * Real.exp (-1 * evenSigEigenvalue h oY i * (t - s)) := by
  set δ := min (-s) (-t) / 2 with hδdef
  have hδ : 0 < δ := by
    have : 0 < min (-s) (-t) := lt_min (by linarith [hs.2]) (by linarith [ht.2])
    linarith
  have hsδ : s < -δ := by
    have : min (-s) (-t) ≤ -s := min_le_left _ _
    have : 0 < min (-s) (-t) := lt_min (by linarith [hs.2]) (by linarith [ht.2])
    linarith
  have htδ : t < -δ := by
    have : min (-s) (-t) ≤ -t := min_le_right _ _
    have : 0 < min (-s) (-t) := lt_min (by linarith [hs.2]) (by linarith [ht.2])
    linarith
  have hU : IsOpen (Set.univ ×ˢ Set.Ioo (-(3 * S.ε / 4)) (-δ) : Set (Y × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hUS : (Set.univ ×ˢ Set.Ioo (-(3 * S.ε / 4)) (-δ) : Set (Y × ℝ)) ⊆ S.c.source :=
    fun p hp => S.src ⟨Set.mem_univ _, by linarith [hp.2.1, S.ε_pos], by linarith [hp.2.2]⟩
  have hχ1 : ∀ p ∈ (Set.univ ×ˢ Set.Ioo (-(3 * S.ε / 4)) (-δ) : Set (Y × ℝ)),
      neckCut S.ε δ p = 1 := fun p hp =>
    neckCutProfile_eq_one S.ε_pos hδ hp.2.1.le hp.2.2.le
  have hJU : ∀ y : Y, ∀ r ∈ Set.Ioo (-(3 * S.ε / 4)) (-δ),
      (y, r) ∈ (Set.univ ×ˢ Set.Ioo (-(3 * S.ε / 4)) (-δ) : Set (Y × ℝ)) :=
    fun y r hr => ⟨Set.mem_univ _, hr⟩
  have hD : ∀ y : Y, ∀ r ∈ Set.Ioo (-(3 * S.ε / 4)) (-δ),
      ((signatureComplex4 g o).dirac f).2.1 (S.c (y, r)) = 0 ∧
        ((signatureComplex4 g o).dirac f).2.2.1 (S.c (y, r)) = 0 ∧
        ((signatureComplex4 g o).dirac f).2.2.2.1 (S.c (y, r)) = 0 ∧
        ((signatureComplex4 g o).dirac f).2.2.2.2 (S.c (y, r)) = 0 := by
    intro y r hr
    obtain ⟨u, hu⟩ := neckReparam_surjOn (t := r) S.ε_pos ⟨by linarith [hr.1, S.ε_pos],
      by linarith [hr.2]⟩
    have hx := hDf (C.toFun (y, u))
    have hc : S.ι (C.toFun (y, u)) = S.c (y, r) := by rw [S.comp (y, u), hu]
    rw [hc] at hx
    exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  have hJ : IsOpen (Set.Ioo (-(3 * S.ε / 4)) (-δ)) := isOpen_Ioo
  have hd := fun r (hr : r ∈ Set.Ioo (-(3 * S.ε / 4)) (-δ)) =>
    hasDerivAt_neckCoef (c := S.c) (h := h) (oY := oY) (g := g) (o := o)
      (χ := neckCut S.ε δ) (hχ := S.tsupport_cut_src hδ) S.neck (tsupport_neckCut S.ε_pos hδ) hU
      hUS hχ1 hJ hJU (-1) (Or.inl ⟨hf, rfl⟩) hD i hr
  have hs' : s ∈ Set.Ioo (-(3 * S.ε / 4)) (-δ) := ⟨hs.1, hsδ⟩
  have ht' : t ∈ Set.Ioo (-(3 * S.ε / 4)) (-δ) := ⟨ht.1, htδ⟩
  rw [S.nE_eq f i hδ hsδ.le, S.nE_eq f i hδ htδ.le, S.nO_eq f i hδ hsδ.le, S.nO_eq f i hδ htδ.le]
  exact ⟨eq_mul_exp_of_hasDerivAt hJ isPreconnected_Ioo (fun r hr => (hd r hr).1) hs' ht',
    eq_mul_exp_of_hasDerivAt hJ isPreconnected_Ioo (fun r hr => (hd r hr).2) hs' ht'⟩

/-- **The APS condition kills the growing modes**: if the neck coefficients of the modes with
`λ < 0` tend to `0` at the boundary `t → 0⁻`, they vanish on `(-3ε/4, 0)`. -/
theorem neckCoef_eq_zero (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (i : evenSigIdx h oY)
    (hAPS : Filter.Tendsto (S.nE f i) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ∧
      Filter.Tendsto (S.nO f i) (nhdsWithin 0 (Set.Iio 0)) (nhds 0))
    {s : ℝ} (hs : s ∈ Set.Ioo (-(3 * S.ε / 4)) 0) : S.nE f i s = 0 ∧ S.nO f i s = 0 := by
  have hev : Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
    Ioo_mem_nhdsLT (by linarith [S.ε_pos])
  have hlim : ∀ a : ℝ, Filter.Tendsto
      (fun t => a * Real.exp (-1 * evenSigEigenvalue h oY i * (t - s)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (a * Real.exp (-1 * evenSigEigenvalue h oY i * (0 - s)))) :=
    fun a => ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : 0 < Real.exp (-1 * evenSigEigenvalue h oY i * (0 - s)) := Real.exp_pos _
  constructor
  · have h1 : Filter.Tendsto (S.nE f i) (nhdsWithin 0 (Set.Iio 0))
        (nhds (S.nE f i s * Real.exp (-1 * evenSigEigenvalue h oY i * (0 - s)))) :=
      (hlim _).congr' (Filter.eventually_of_mem hev fun t ht =>
        ((S.neckCoef_exp hf hDf i hs ht).1).symm)
    have h2 := tendsto_nhds_unique h1 hAPS.1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hpos.ne'
  · have h1 : Filter.Tendsto (S.nO f i) (nhdsWithin 0 (Set.Iio 0))
        (nhds (S.nO f i s * Real.exp (-1 * evenSigEigenvalue h oY i * (0 - s)))) :=
      (hlim _).congr' (Filter.eventually_of_mem hev fun t ht =>
        ((S.neckCoef_exp hf hDf i hs ht).2).symm)
    have h2 := tendsto_nhds_unique h1 hAPS.2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hpos.ne'

/-- The end coefficients of `ι^*f` are the neck coefficients at `φ(u)`. -/
theorem evenCoef_pullU (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) {u : ℝ}
    (hu : -(3 * S.ε / 4) ≤ neckReparam S.ε u) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices (S.pullU f) u)) =
      S.nE f i (neckReparam S.ε u) := by
  have hδ : 0 < -neckReparam S.ε u := by linarith [(neckReparam_mem S.ε_pos u).2]
  rw [S.nE_eq f i hδ (by linarith)]
  unfold CylindricalEnd.evenSlices neckEvenSlices
  rw [← S.slice_model_eq f.1 hδ hu (by linarith), ← S.slice_model_eq f.2.2.1 hδ hu (by linarith)]
  rfl

theorem oddCoef_pullU (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) {u : ℝ}
    (hu : -(3 * S.ε / 4) ≤ neckReparam S.ε u) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices (S.pullU f) u)) =
      S.nO f i (neckReparam S.ε u) := by
  have hδ : 0 < -neckReparam S.ε u := by linarith [(neckReparam_mem S.ε_pos u).2]
  rw [S.nO_eq f i hδ (by linarith)]
  unfold CylindricalEnd.oddSlices neckOddSlices
  rw [← S.slice_model_eq f.2.1 hδ hu (by linarith), ← S.slice_model_eq f.2.2.2.1 hδ hu (by linarith)]
  rfl

end IsoElongation

end NeckModeData

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section ModelSeries

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

/-- The start-up profile `β(u) = smoothTransition(64u/ε)`. -/
def seriesStart (ε u : ℝ) : ℝ := Real.smoothTransition (u / (ε / 64))

theorem contDiff_seriesStart (ε : ℝ) : ContDiff ℝ ∞ (seriesStart ε) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.div_const _)

theorem seriesStart_of_neg {ε u : ℝ} (hε : 0 < ε) (hu : u < 0) : seriesStart ε u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.le (by positivity))

theorem seriesStart_eq_one {ε u : ℝ} (hε : 0 < ε) (hu : ε / 64 ≤ u) : seriesStart ε u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr hu)

namespace IsoElongation

/-- Even series coefficients `aᵢ(u) = cᵢ β(u) e^{-λᵢ u}`, `cᵢ` the neck coefficient at `-ε/2`. -/
def serA (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (u : ℝ) : ℝ :=
  S.nE f i (-(S.ε / 2)) * (seriesStart S.ε u * Real.exp (-evenSigEigenvalue h oY i * (u - 0)))

/-- Odd series coefficients. -/
def serB (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (u : ℝ) : ℝ :=
  S.nO f i (-(S.ε / 2)) * (seriesStart S.ε u * Real.exp (-evenSigEigenvalue h oY i * (u - 0)))

/-- The APS hypothesis for `Ω⁻` at the boundary. -/
def APSMinus (S : IsoElongation C g o) (f : TupM) : Prop :=
  ∀ i, evenSigEigenvalue h oY i < 0 →
    Filter.Tendsto (S.nE f i) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ∧
      Filter.Tendsto (S.nO f i) (nhdsWithin 0 (Set.Iio 0)) (nhds 0)

omit [CompactSpace Y] in
theorem mem_J (S : IsoElongation C g o) : -(S.ε / 2) ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ) :=
  ⟨by linarith [S.ε_pos], by linarith [S.ε_pos]⟩

theorem contDiff_serA (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.serA f i) :=
  contDiff_const.mul ((contDiff_seriesStart S.ε).mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem contDiff_serB (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.serB f i) :=
  contDiff_const.mul ((contDiff_seriesStart S.ε).mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem coeffRapid_serA (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    CoeffRapid (S.serA f) (evenSigEigenvalue h oY) Set.univ :=
  coeffRapid_cutoff_exp h oY (fun i => S.nE f i (-(S.ε / 2))) (fun i => -evenSigEigenvalue h oY i) (contDiff_seriesStart S.ε)
    (u₀ := 0) (fun u hu => seriesStart_of_neg S.ε_pos hu)
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.neckCoef_eq_zero hf hDf i (hAPS i hlt) S.mem_J).1)
    (fun i => by rw [abs_neg])
    (fun N => by
      have hδ : (0 : ℝ) < S.ε / 2 := by linarith [S.ε_pos]
      have e : ∀ i, S.nE f i (-(S.ε / 2)) = inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
          (neckEvenSlices S.c (neckCut S.ε (S.ε / 2)) (S.tsupport_cut_src hδ) f (-(S.ε / 2)))) :=
        fun i => S.nE_eq f i hδ le_rfl
      simp only [e]
      exact summable_evenCoef_mul_pow h oY _ N)

theorem coeffRapid_serB (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    CoeffRapid (S.serB f) (evenSigEigenvalue h oY) Set.univ :=
  coeffRapid_cutoff_exp h oY (fun i => S.nO f i (-(S.ε / 2))) (fun i => -evenSigEigenvalue h oY i) (contDiff_seriesStart S.ε)
    (u₀ := 0) (fun u hu => seriesStart_of_neg S.ε_pos hu)
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.neckCoef_eq_zero hf hDf i (hAPS i hlt) S.mem_J).2)
    (fun i => by rw [abs_neg])
    (fun N => by
      have hδ : (0 : ℝ) < S.ε / 2 := by linarith [S.ε_pos]
      have e : ∀ i, S.nO f i (-(S.ε / 2)) = inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
          (neckOddSlices S.c h oY (neckCut S.ε (S.ε / 2)) (S.tsupport_cut_src hδ) f (-(S.ε / 2)))) :=
        fun i => S.nO_eq f i hδ le_rfl
      simp only [e]
      exact summable_evenCoef_mul_pow h oY _ N)

/-- **The model series** `W ∈ Ω⁻(Y × ℝ)` of `f`. -/
def serW (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  minusOfTuple h oY (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS))

theorem serW_mem (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    S.serW hf hDf hAPS ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus :=
  minusOfTuple_mem_minus h oY _

/-- `W` solves `D = 0` for `u > ε/64`. -/
theorem serW_dirac (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {t : ℝ} (ht : S.ε / 64 < t) (y : Y) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (S.serW hf hDf hAPS)
    D.1 (y, t) = 0 ∧ D.2.1 (y, t) = 0 ∧ D.2.2.1 (y, t) = 0 ∧ D.2.2.2.1 (y, t) = 0 ∧
      D.2.2.2.2 (y, t) = 0 := by
  have hev : ∀ᶠ r in nhds t, seriesStart S.ε r = 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr => seriesStart_eq_one S.ε_pos hr.le
  have hdA : ∀ i, HasDerivAt (S.serA f i) (-evenSigEigenvalue h oY i * S.serA f i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.nE f i (-(S.ε / 2)) *
        Real.exp (-evenSigEigenvalue h oY i * (r - 0)))
        (S.nE f i (-(S.ε / 2)) * (Real.exp (-evenSigEigenvalue h oY i * (t - 0)) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const 0).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold serA
      rw [hr, one_mul]
    · unfold serA
      rw [seriesStart_eq_one S.ε_pos ht.le]
      ring
  have hdB : ∀ i, HasDerivAt (S.serB f i) (-evenSigEigenvalue h oY i * S.serB f i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.nO f i (-(S.ε / 2)) *
        Real.exp (-evenSigEigenvalue h oY i * (r - 0)))
        (S.nO f i (-(S.ε / 2)) * (Real.exp (-evenSigEigenvalue h oY i * (t - 0)) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const 0).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold serB
      rw [hr, one_mul]
    · unfold serB
      rw [seriesStart_eq_one S.ε_pos ht.le]
      ring
  exact eoMinus_dirac_eq_zero h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS) hdA hdB y

end IsoElongation

end ModelSeries

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section MinusSliceMatch

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **Matching at a time slice**: `W ∈ Ω⁻` agrees with `m` on `Y × {t}` once the tangential
slices agree there and `m` is pointwise in `Ω⁻` along `Y × {t}`. -/
theorem eq_apply_of_slices_of_tau (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) {W m : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hW : W ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (t : ℝ)
    (hτ : ∀ y' : Y,
      let T := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).tau m
      T.1 (y', t) = (-m).1 (y', t) ∧ T.2.1 (y', t) = (-m).2.1 (y', t) ∧
        T.2.2.1 (y', t) = (-m).2.2.1 (y', t) ∧ T.2.2.2.1 (y', t) = (-m).2.2.2.1 (y', t) ∧
        T.2.2.2.2 (y', t) = (-m).2.2.2.2 (y', t))
    (h0 : slice t W.1 = slice t m.1) (h1 : slice t W.2.1 = slice t m.2.1)
    (h2 : slice t W.2.2.1 = slice t m.2.2.1) (h3 : slice t W.2.2.2.1 = slice t m.2.2.2.1)
    (y : Y) :
    W.1 (y, t) = m.1 (y, t) ∧ W.2.1 (y, t) = m.2.1 (y, t) ∧ W.2.2.1 (y, t) = m.2.2.1 (y, t) ∧
      W.2.2.2.1 (y, t) = m.2.2.2.1 (y, t) ∧ W.2.2.2.2 (y, t) = m.2.2.2.2 (y, t) := by
  have hPmem : (1 / 2 : ℝ) • (m - (signatureComplex4 (productMetric h)
      (timeFirstOrientation h oY)).tau m) ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := by
    rw [StarComplex4.Data.mem_minus, map_smul, map_sub, StarComplex4.Data.tau_tau,
      ← smul_neg, neg_sub]
  have hv : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (a : V),
      (1 / 2 : ℝ) • (a + (-1 : ℝ) • ((-1 : ℝ) • a)) = a := by
    intro V _ _ a
    module
  have hPt : ∀ y' : Y,
      let Pm := (1 / 2 : ℝ) • (m - (signatureComplex4 (productMetric h)
        (timeFirstOrientation h oY)).tau m)
      Pm.1 (y', t) = m.1 (y', t) ∧ Pm.2.1 (y', t) = m.2.1 (y', t) ∧
        Pm.2.2.1 (y', t) = m.2.2.1 (y', t) ∧ Pm.2.2.2.1 (y', t) = m.2.2.2.1 (y', t) ∧
        Pm.2.2.2.2 (y', t) = m.2.2.2.2 (y', t) := by
    intro y' Pm
    obtain ⟨t0, t1, t2, t3, t4⟩ := hτ y'
    simp only [Pm, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      DifferentialForm.smul_apply, DifferentialForm.sub_apply, t0, t1, t2, t3, t4, Prod.fst_neg,
      Prod.snd_neg, DifferentialForm.neg_apply]
    exact ⟨hv _, hv _, hv _, hv _, hv _⟩
  have hsl : ∀ {k : ℕ} (a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      (∀ y' : Y, a (y', t) = b (y', t)) → slice t a = slice t b := by
    intro k a b hab
    apply ContMDiffSection.ext
    intro y'
    ext w
    rw [slice_apply_apply, slice_apply_apply, hab y']
  have hz : ∀ {k : ℕ} (a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      slice t a = slice t b → slice t (a - b) = 0 := by
    intro k a b hab
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, slice_add, slice_smul, ← hab, neg_one_smul,
      add_neg_cancel]
  have hZ := sub_mem hW hPmem
  obtain ⟨z0, z1, z2, z3, z4⟩ := minus_apply_eq_zero_of_slices h oY hZ t
    (hz _ _ (h0.trans (hsl _ _ fun y' => (hPt y').1).symm))
    (hz _ _ (h1.trans (hsl _ _ fun y' => (hPt y').2.1).symm))
    (hz _ _ (h2.trans (hsl _ _ fun y' => (hPt y').2.2.1).symm))
    (hz _ _ (h3.trans (hsl _ _ fun y' => (hPt y').2.2.2.1).symm)) y
  have hw : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (a b : V), a + (-1 : ℝ) • b = 0 →
      a = b := by
    intro V _ _ a b hab
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hab
    exact hab
  simp only [Prod.fst_sub, Prod.snd_sub, DifferentialForm.sub_apply] at z0 z1 z2 z3 z4
  obtain ⟨p0, p1, p2, p3, p4⟩ := hPt y
  exact ⟨(hw _ _ z0).trans p0, (hw _ _ z1).trans p1, (hw _ _ z2).trans p2, (hw _ _ z3).trans p3,
    (hw _ _ z4).trans p4⟩

end MinusSliceMatch

section ModelMatch

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

omit [CompactSpace Y] in
/-- On the window the model lies in `Ω⁻` pointwise. -/
theorem model_tau_window (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) {p : Y × ℝ} (hp1 : -(S.ε / 8) < p.2)
    (hp2 : p.2 < S.ε / 8) :
    let T := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).tau (S.model f)
    T.1 p = (-S.model f).1 p ∧ T.2.1 p = (-S.model f).2.1 p ∧ T.2.2.1 p = (-S.model f).2.2.1 p ∧
      T.2.2.2.1 p = (-S.model f).2.2.2.1 p ∧ T.2.2.2.2 p = (-S.model f).2.2.2.2 p :=
  minus_apply_of_mapPullAt (S.iso_Φ hp1 hp2) (S.orient_Φ hp1 hp2)
    ⟨S.mapPullAt_model _ p, S.mapPullAt_model _ p, S.mapPullAt_model _ p, S.mapPullAt_model _ p,
      S.mapPullAt_model _ p⟩ hf

omit [CompactSpace Y] in
theorem evenSlices_model (S : IsoElongation C g o) (f : TupM) (t : ℝ) :
    C.evenSlices (S.pullU f) t = (slice t (S.model f).1, slice t (S.model f).2.2.1) := rfl

omit [CompactSpace Y] in
theorem oddSlices_model (S : IsoElongation C g o) (f : TupM) (t : ℝ) :
    C.oddSlices (S.pullU f) t =
      (evenOddStar h oY).symm (slice t (S.model f).2.1, -slice t (S.model f).2.2.2.1) := rfl

private theorem mm_even (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f)
    {t : ℝ} (ht1 : S.ε / 64 ≤ t) (ht2 : t ≤ S.ε / 8) (j : evenSigIdx h oY) :
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (C.evenSlices (S.pullU f) t)) =
      S.serA f j t ∧
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (C.oddSlices (S.pullU f) t)) =
      S.serB f j t := by
  have hφ : neckReparam S.ε t = t - S.ε / 2 :=
    neckReparam_eq S.ε_pos (by linarith [S.ε_pos]) ht2
  have hφ' : -(3 * S.ε / 4) ≤ neckReparam S.ε t := by rw [hφ]; linarith [S.ε_pos]
  have hJ : t - S.ε / 2 ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ) :=
    ⟨by linarith [S.ε_pos], by linarith [S.ε_pos]⟩
  obtain ⟨e1, e2⟩ := S.neckCoef_exp hf hDf j S.mem_J hJ
  have hst : seriesStart S.ε t = 1 := seriesStart_eq_one S.ε_pos ht1
  refine ⟨?_, ?_⟩
  · rw [S.evenCoef_pullU f j hφ', hφ, e1]
    unfold serA
    rw [hst, one_mul]
    congr 2
    ring
  · rw [S.oddCoef_pullU f j hφ', hφ, e2]
    unfold serB
    rw [hst, one_mul]
    congr 2
    ring

/-- **The series agrees with the model on the window strip** `ε/64 < u < ε/8`. -/
theorem serW_eq_model (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {t : ℝ} (ht1 : S.ε / 64 < t) (ht2 : t < S.ε / 8) (y : Y) :
    (S.serW hf hDf hAPS).1 (y, t) = (S.model f).1 (y, t) ∧
      (S.serW hf hDf hAPS).2.1 (y, t) = (S.model f).2.1 (y, t) ∧
      (S.serW hf hDf hAPS).2.2.1 (y, t) = (S.model f).2.2.1 (y, t) ∧
      (S.serW hf hDf hAPS).2.2.2.1 (y, t) = (S.model f).2.2.2.1 (y, t) ∧
      (S.serW hf hDf hAPS).2.2.2.2 (y, t) = (S.model f).2.2.2.2 (y, t) := by
  have hn1 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) (S.serB f)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) (S.serA f)
    (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) (S.serB f)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)
  obtain ⟨s0, s1, s2, s3⟩ := slices_minusOfTuple h oY (eoTuple h oY (S.contDiff_serA f)
    (S.coeffRapid_serA hf hDf hAPS) (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS))
    hn1 hn2 hn3 t
  have hcoef := fun j => mm_even S hf hDf ht1.le ht2.le j
  have hev : (slice t (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
      (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).1,
      slice t (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
      (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.2.1) =
      (slice t (S.model f).1, slice t (S.model f).2.2.1) := by
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eoTuple_evenCoef, ← S.evenSlices_model, (hcoef j).1, sub_self]
  have hod : (slice t (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
      (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.1,
      slice t (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
      (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.2.2) =
      (slice t (S.model f).2.1, -slice t (S.model f).2.2.2.1) := by
    apply (evenOddStar h oY).symm.injective
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eoTuple_oddCoef, ← S.oddSlices_model, (hcoef j).2, sub_self]
  have hwin : -(S.ε / 8) < t := by linarith [S.ε_pos]
  exact eq_apply_of_slices_of_tau h oY (S.serW_mem hf hDf hAPS) t
    (fun y' => S.model_tau_window hf (p := (y', t)) hwin ht2)
    (s0.trans (congrArg Prod.fst hev)) (s1.trans (congrArg Prod.fst hod))
    (s2.trans (congrArg Prod.snd hev)) (neg_inj.mp (s3.trans (congrArg Prod.snd hod))) y

end IsoElongation

end ModelMatch

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section MapPullReverse

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric IM M}
  {oN : ManifoldOrientation IN N 4} {oM : ManifoldOrientation IM M 4}
  {φ : N → M} {L : ∀ q : N, TangentSpace IN q ≃L[ℝ] TangentSpace IM (φ q)}

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
/-- The value of `α` at `φ q` is recovered from `w q` through `(L q)⁻¹`. -/
theorem MapPullAt.apply_symm {k : ℕ} {w : DifferentialForm IN N k}
    {α : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q)
    (v : Fin k → TangentSpace IM (φ q)) :
    α (φ q) v = w q (fun i => (L q).symm (v i)) := by
  rw [h1]
  show _ = (α (φ q)) (fun i => (L q) ((L q).symm (v i)))
  simp only [ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.unique_right {k : ℕ} {w : DifferentialForm IN N k}
    {α β : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q)
    (h2 : MapPullAt φ L w β q) : α (φ q) = β (φ q) := by
  ext v
  rw [h1.apply_symm v, h2.apply_symm v]

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [BoundarylessManifold IN N]
  [BoundarylessManifold IM M] in
theorem MapPullAt.eq_zero_rev {k : ℕ} {w : DifferentialForm IN N k}
    {α : DifferentialForm IM M k} {q : N} (h1 : MapPullAt φ L w α q) (hw : w q = 0) :
    α (φ q) = 0 := by
  ext v
  rw [h1.apply_symm v, hw]
  rfl

/-- **`Ω⁻` transfers back** along a map that is an oriented isometry at `q`: if `w ∈ Ω⁻` is the
pullback of `α` at `q`, then `α` is pointwise in `Ω⁻` at `φ q`. -/
theorem minus_apply_of_mapPullAt_rev {q : N}
    (hiso : ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
    (hor : Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
    {w : DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4}
    {α : DifferentialForm IM M 0 × DifferentialForm IM M 1 × DifferentialForm IM M 2 ×
      DifferentialForm IM M 3 × DifferentialForm IM M 4}
    (h1 : MapPullAt φ L w.1 α.1 q ∧ MapPullAt φ L w.2.1 α.2.1 q ∧
      MapPullAt φ L w.2.2.1 α.2.2.1 q ∧ MapPullAt φ L w.2.2.2.1 α.2.2.2.1 q ∧
      MapPullAt φ L w.2.2.2.2 α.2.2.2.2 q)
    (hw : w ∈ (signatureComplex4 gN oN).minus) :
    let T := (signatureComplex4 gM oM).tau α
    T.1 (φ q) = (-α).1 (φ q) ∧ T.2.1 (φ q) = (-α).2.1 (φ q) ∧
      T.2.2.1 (φ q) = (-α).2.2.1 (φ q) ∧ T.2.2.2.1 (φ q) = (-α).2.2.2.1 (φ q) ∧
      T.2.2.2.2 (φ q) = (-α).2.2.2.2 (φ q) := by
  intro T
  have hτ : (signatureComplex4 gN oN).tau w = -w := (signatureComplex4 gN oN).mem_minus.mp hw
  obtain ⟨a0, a1, a2, a3, a4⟩ := h1
  have e0 := congrArg Prod.fst hτ
  have e1 := congrArg (fun x => x.2.1) hτ
  have e2 := congrArg (fun x => x.2.2.1) hτ
  have e3 := congrArg (fun x => x.2.2.2.1) hτ
  have e4 := congrArg (fun x => x.2.2.2.2) hτ
  simp only [StarComplex4.Data.tau_apply, Prod.fst_neg, Prod.snd_neg] at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have t := (a4.star4 hiso hor).neg
    show (-metricHodgeStarFourForm gM oM α.2.2.2.2) (φ q) = (-α.1) (φ q)
    have t' : MapPullAt φ L (-w.1) (-metricHodgeStarFourForm gM oM α.2.2.2.2) q := by
      have := t
      rw [show -metricHodgeStarFourForm gN oN w.2.2.2.2 = -w.1 from e0] at this
      exact this
    exact t'.unique_right a0.neg
  · have t := a3.star3 hiso hor
    show metricHodgeStarThreeForm gM oM α.2.2.2.1 (φ q) = (-α.2.1) (φ q)
    have t' : MapPullAt φ L (-w.2.1) (metricHodgeStarThreeForm gM oM α.2.2.2.1) q := by
      have := t
      rw [show metricHodgeStarThreeForm gN oN w.2.2.2.1 = -w.2.1 from e1] at this
      exact this
    exact t'.unique_right a1.neg
  · have t := a2.star2 hiso hor
    show metricHodgeStarTwoForm gM oM α.2.2.1 (φ q) = (-α.2.2.1) (φ q)
    have t' : MapPullAt φ L (-w.2.2.1) (metricHodgeStarTwoForm gM oM α.2.2.1) q := by
      have := t
      rw [show metricHodgeStarTwoForm gN oN w.2.2.1 = -w.2.2.1 from e2] at this
      exact this
    exact t'.unique_right a2.neg
  · have t := (a1.star1 hiso hor).neg
    show (-metricHodgeStarOneForm gM oM α.2.1) (φ q) = (-α.2.2.2.1) (φ q)
    have t' : MapPullAt φ L (-w.2.2.2.1) (-metricHodgeStarOneForm gM oM α.2.1) q := by
      have := t
      rw [show -metricHodgeStarOneForm gN oN w.2.1 = -w.2.2.2.1 from e3] at this
      exact this
    exact t'.unique_right a3.neg
  · have t := (a0.star0 hiso hor).neg
    show (-metricHodgeStarZeroForm4 gM oM α.1) (φ q) = (-α.2.2.2.2) (φ q)
    have t' : MapPullAt φ L (-w.2.2.2.2) (-metricHodgeStarZeroForm4 gM oM α.1) q := by
      have := t
      rw [show -metricHodgeStarZeroForm4 gN oN w.1 = -w.2.2.2.2 from e4] at this
      exact this
    exact t'.unique_right a4.neg

end MapPullReverse

section GlueCut

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The gluing cut-off `ζ(y, u) = β((u - 3ε/64)/(ε/64))`: `0` for `u ≤ 3ε/64`, `1` for
`u ≥ ε/16`. -/
def glueCut (ε : ℝ) : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p => Real.smoothTransition ((p.2 - 3 * ε / 64) / (ε / 64)),
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).contMDiff.comp contMDiff_snd⟩

omit [IsManifold (𝓡 3) ∞ Y] in
theorem glueCut_eq_zero {ε : ℝ} (hε : 0 < ε) {p : Y × ℝ} (hp : p.2 ≤ 3 * ε / 64) :
    glueCut ε p = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

omit [IsManifold (𝓡 3) ∞ Y] in
theorem glueCut_eq_one {ε : ℝ} (hε : 0 < ε) {p : Y × ℝ} (hp : 4 * ε / 64 ≤ p.2) :
    glueCut ε p = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))

end GlueCut

section GlueOneForm

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

omit [T2Space Y] in
theorem glue_eq_zero {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    {w m : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hwm : ∀ q : Y × ℝ, ε / 64 < q.2 → q.2 < ε / 8 → w q = m q) {q : Y × ℝ}
    (hq : q.2 < ε / 8) : smulFun (glueCut ε) (w - m) q = 0 := by
  rw [smulFun_apply]
  by_cases h3 : q.2 ≤ 3 * ε / 64
  · rw [glueCut_eq_zero hε h3, zero_smul]
  · have hz : (w - m) q = 0 := by
      rw [DifferentialForm.sub_apply, hwm q (by linarith [not_le.mp h3]) hq]
      ext v
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      show _ = (0 : ℝ)
      ring
    rw [hz, smul_zero]

omit [T2Space Y] in
theorem glue_add_eq {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    {w m : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hwm : ∀ q : Y × ℝ, ε / 64 < q.2 → q.2 < ε / 8 → w q = m q) {q : Y × ℝ}
    (hq : ε / 64 < q.2) : m q + smulFun (glueCut ε) (w - m) q = w q := by
  rw [smulFun_apply, DifferentialForm.sub_apply]
  by_cases h4 : 4 * ε / 64 ≤ q.2
  · rw [glueCut_eq_one hε h4]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  · rw [hwm q hq (by linarith [not_le.mp h4])]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring

namespace CylindricalEnd

/-- **The glued form is the series on the end**: `e^*(α + push(ζ(w - e^*α))) = w` for
`u > ε/64`. -/
theorem pullAt_glue (C : CylindricalEnd U Y g o h oY) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k}
    (hwm : ∀ q : Y × ℝ, ε / 64 < q.2 → q.2 < ε / 8 →
      w q = DifferentialForm.pullback C.toFun C.contMDiff α q) {p : Y × ℝ} (hp : ε / 64 < p.2) :
    C.PullAt w (α + C.endPush (ε / 8)
      (smulFun (glueCut ε) (w - DifferentialForm.pullback C.toFun C.contMDiff α))) p := by
  have h1 := (C.pullAt_pullback α p).add C
    (C.pullAt_endPush (ε / 8) (fun q hq => glue_eq_zero hε hwm hq) p)
  unfold PullAt at h1 ⊢
  rw [← h1, DifferentialForm.add_apply, glue_add_eq hε hwm hp]

/-- **The glued form is the original form** off `e(Y × [ε/8, ∞))`. -/
theorem glue_apply_of_notMem (C : CylindricalEnd U Y g o h oY) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k}
    (hwm : ∀ q : Y × ℝ, ε / 64 < q.2 → q.2 < ε / 8 →
      w q = DifferentialForm.pullback C.toFun C.contMDiff α q) {x : U}
    (hx : x ∉ C.toFun '' {p | ε / 8 ≤ p.2}) :
    (α + C.endPush (ε / 8)
      (smulFun (glueCut ε) (w - DifferentialForm.pullback C.toFun C.contMDiff α))) x = α x := by
  rw [DifferentialForm.add_apply,
    C.endPush_eq_zero_of (ε / 8) (fun q hq => glue_eq_zero hε hwm hq) hx, add_zero]

end CylindricalEnd

end GlueOneForm

section GlueTuple

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

/-- **The glued solution** `F = ι^*f + push(ζ (W - e^*ι^*f))` on `U`. -/
def glueF (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4 :=
  ((S.pullU f).1 + C.endPush (S.ε / 8)
      (smulFun (glueCut S.ε) ((S.serW hf hDf hAPS).1 - (S.model f).1)),
    (S.pullU f).2.1 + C.endPush (S.ε / 8)
      (smulFun (glueCut S.ε) ((S.serW hf hDf hAPS).2.1 - (S.model f).2.1)),
    (S.pullU f).2.2.1 + C.endPush (S.ε / 8)
      (smulFun (glueCut S.ε) ((S.serW hf hDf hAPS).2.2.1 - (S.model f).2.2.1)),
    (S.pullU f).2.2.2.1 + C.endPush (S.ε / 8)
      (smulFun (glueCut S.ε) ((S.serW hf hDf hAPS).2.2.2.1 - (S.model f).2.2.2.1)),
    (S.pullU f).2.2.2.2 + C.endPush (S.ε / 8)
      (smulFun (glueCut S.ε) ((S.serW hf hDf hAPS).2.2.2.2 - (S.model f).2.2.2.2)))

/-- On the end `u > ε/64`, `F` pulls back to the series `W`. -/
theorem glueF_pullAt (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {p : Y × ℝ} (hp : S.ε / 64 < p.2) :
    C.PullAtAll (S.serW hf hDf hAPS) (S.glueF hf hDf hAPS) p :=
  ⟨C.pullAt_glue S.ε_pos (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).1) hp,
    C.pullAt_glue S.ε_pos (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.1) hp,
    C.pullAt_glue S.ε_pos (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.1) hp,
    C.pullAt_glue S.ε_pos (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.2.1) hp,
    C.pullAt_glue S.ε_pos (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.2.2) hp⟩

/-- Off `e(Y × [ε/8, ∞))`, `F = ι^*f`. -/
theorem glueF_apply (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {x : U} (hx : x ∉ C.toFun '' {p | S.ε / 8 ≤ p.2}) :
    (S.glueF hf hDf hAPS).1 x = (S.pullU f).1 x ∧
      (S.glueF hf hDf hAPS).2.1 x = (S.pullU f).2.1 x ∧
      (S.glueF hf hDf hAPS).2.2.1 x = (S.pullU f).2.2.1 x ∧
      (S.glueF hf hDf hAPS).2.2.2.1 x = (S.pullU f).2.2.2.1 x ∧
      (S.glueF hf hDf hAPS).2.2.2.2 x = (S.pullU f).2.2.2.2 x :=
  ⟨C.glue_apply_of_notMem S.ε_pos
      (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).1) hx,
    C.glue_apply_of_notMem S.ε_pos
      (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.1) hx,
    C.glue_apply_of_notMem S.ε_pos
      (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.1) hx,
    C.glue_apply_of_notMem S.ε_pos
      (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.2.1) hx,
    C.glue_apply_of_notMem S.ε_pos
      (fun q h1 h2 => (S.serW_eq_model hf hDf hAPS h1 h2 q.1).2.2.2.2) hx⟩

/-- **`F ∈ Ω⁻`** for the elongated metric. -/
theorem glueF_mem_minus (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    S.glueF hf hDf hAPS ∈ (signatureComplex4 ĝ oU).minus := by
  rw [StarComplex4.Data.mem_minus]
  have key : ∀ x : U,
      ((signatureComplex4 ĝ oU).tau (S.glueF hf hDf hAPS)).1 x =
          (-S.glueF hf hDf hAPS).1 x ∧
        ((signatureComplex4 ĝ oU).tau (S.glueF hf hDf hAPS)).2.1 x =
          (-S.glueF hf hDf hAPS).2.1 x ∧
        ((signatureComplex4 ĝ oU).tau (S.glueF hf hDf hAPS)).2.2.1 x =
          (-S.glueF hf hDf hAPS).2.2.1 x ∧
        ((signatureComplex4 ĝ oU).tau (S.glueF hf hDf hAPS)).2.2.2.1 x =
          (-S.glueF hf hDf hAPS).2.2.2.1 x ∧
        ((signatureComplex4 ĝ oU).tau (S.glueF hf hDf hAPS)).2.2.2.2 x =
          (-S.glueF hf hDf hAPS).2.2.2.2 x := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | S.ε / 8 ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp0 : 0 ≤ p.2 := by
        have : S.ε / 8 ≤ p.2 := hp
        linarith [S.ε_pos]
      exact minus_apply_of_mapPullAt_rev (φ := C.toFun) (L := C.deriv)
        (C.isometry p hp0) (C.orientation p hp0)
        (S.glueF_pullAt hf hDf hAPS (by have : S.ε / 8 ≤ p.2 := hp; linarith [S.ε_pos]))
        (S.serW_mem hf hDf hAPS)
    · obtain ⟨e0, e1, e2, e3, e4⟩ := S.glueF_apply hf hDf hAPS hx
      exact minus_apply_of_mapPullAt (φ := S.ι) (L := S.L) (S.isom x hx) (S.orient x)
        ⟨e0.trans (S.mapPullAt_pullU _ x), e1.trans (S.mapPullAt_pullU _ x),
          e2.trans (S.mapPullAt_pullU _ x), e3.trans (S.mapPullAt_pullU _ x),
          e4.trans (S.mapPullAt_pullU _ x)⟩ hf
  exact Prod.ext (ContMDiffSection.ext fun x => (key x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (key x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.2.1)
          (ContMDiffSection.ext fun x => (key x).2.2.2.2))))

/-- **`D F = 0`** for the elongated metric. -/
theorem glueF_dirac (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    (signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS) = 0 := by
  have key : ∀ x : U,
      ((signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS)).1 x = 0 ∧
        ((signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS)).2.1 x = 0 ∧
        ((signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS)).2.2.1 x = 0 ∧
        ((signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS)).2.2.2.1 x = 0 ∧
        ((signatureComplex4 ĝ oU).dirac (S.glueF hf hDf hAPS)).2.2.2.2 x = 0 := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | S.ε / 8 ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : S.ε / 8 ≤ p.2 := hp
      have hO : IsOpen {q : Y × ℝ | S.ε / 16 < q.2} := isOpen_lt continuous_const continuous_snd
      have hm := mapPullAt_dirac (gN := productMetric h) (oN := timeFirstOrientation h oY)
        (gM := ĝ) (oM := oU) C.contMDiff C.deriv_apply hO
        (fun q hq => C.isometry q (by have : S.ε / 16 < q.2 := hq; linarith [S.ε_pos]))
        (fun q hq => C.orientation q (by have : S.ε / 16 < q.2 := hq; linarith [S.ε_pos]))
        (w := S.serW hf hDf hAPS) (α := S.glueF hf hDf hAPS)
        (fun q hq => S.glueF_pullAt hf hDf hAPS
          (by have : S.ε / 16 < q.2 := hq; linarith [S.ε_pos]))
        (p := p) (show S.ε / 16 < p.2 by linarith [S.ε_pos])
      obtain ⟨h0, h1, h2, h3, h4⟩ := hm
      obtain ⟨z0, z1, z2, z3, z4⟩ :=
        S.serW_dirac hf hDf hAPS (t := p.2) (by linarith [S.ε_pos]) p.1
      exact ⟨h0.eq_zero_rev z0, h1.eq_zero_rev z1, h2.eq_zero_rev z2, h3.eq_zero_rev z3,
        h4.eq_zero_rev z4⟩
    · have hO : IsOpen (C.toFun '' {p | S.ε / 8 ≤ p.2})ᶜ :=
        (C.isClosed_image_Ici (S.ε / 8)).isOpen_compl
      have hm := mapPullAt_dirac (gN := ĝ) (oN := oU) (gM := g) (oM := o) S.smooth S.L_apply hO
        (fun q hq => S.isom q hq) (fun q _ => S.orient q)
        (w := S.glueF hf hDf hAPS) (α := f)
        (fun q hq => by
          obtain ⟨e0, e1, e2, e3, e4⟩ := S.glueF_apply hf hDf hAPS hq
          exact ⟨e0.trans (S.mapPullAt_pullU _ q), e1.trans (S.mapPullAt_pullU _ q),
            e2.trans (S.mapPullAt_pullU _ q), e3.trans (S.mapPullAt_pullU _ q),
            e4.trans (S.mapPullAt_pullU _ q)⟩)
        (p := x) hx
      obtain ⟨h0, h1, h2, h3, h4⟩ := hm
      obtain ⟨z0, z1, z2, z3, z4⟩ := hDf x
      exact ⟨h0.eq_zero_of z0, h1.eq_zero_of z1, h2.eq_zero_of z2, h3.eq_zero_of z3,
        h4.eq_zero_of z4⟩
  exact Prod.ext (ContMDiffSection.ext fun x => (key x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (key x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.2.1)
          (ContMDiffSection.ext fun x => (key x).2.2.2.2))))

omit [CompactSpace Y] in
private theorem gl_slice {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {s : ℝ}
    (hs : ∀ y : Y, C.PullAt w α (y, s)) :
    slice s (DifferentialForm.pullback C.toFun C.contMDiff α) = slice s w := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, slice_apply_apply, (C.pullAt_pullback α (y, s)).trans (hs y).symm]

/-- The end slices of `F` are those of the series for `u > ε/64`. -/
theorem glueF_slices (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {s : ℝ} (hs : S.ε / 64 < s) :
    C.evenSlices (S.glueF hf hDf hAPS) s =
        (slice s (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
          (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).1,
        slice s (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
          (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.2.1) ∧
      C.oddSlices (S.glueF hf hDf hAPS) s = (evenOddStar h oY).symm
        (slice s (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
          (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.1,
        slice s (eoTuple h oY (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
          (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)).2.2.2) := by
  have hn1 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) (S.serB f)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) (S.serA f)
    (S.contDiff_serA f) (S.coeffRapid_serA hf hDf hAPS)
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) (S.serB f)
    (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS)
  obtain ⟨s0, s1, s2, s3⟩ := slices_minusOfTuple h oY (eoTuple h oY (S.contDiff_serA f)
    (S.coeffRapid_serA hf hDf hAPS) (S.contDiff_serB f) (S.coeffRapid_serB hf hDf hAPS))
    hn1 hn2 hn3 s
  have hP := fun y : Y => S.glueF_pullAt hf hDf hAPS (p := (y, s)) hs
  refine ⟨?_, ?_⟩
  · unfold CylindricalEnd.evenSlices
    rw [gl_slice fun y => (hP y).1, gl_slice fun y => (hP y).2.2.1]
    exact Prod.ext s0 s2
  · unfold CylindricalEnd.oddSlices
    rw [gl_slice fun y => (hP y).2.1,
      gl_slice fun y => (hP y).2.2.2.1]
    exact congrArg (evenOddStar h oY).symm (Prod.ext s1 s3)

end IsoElongation

end GlueTuple

section GlueKernel

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

/-- **K4 (`Ω⁻`): the glued form is an extended `L²` solution** on the elongation. -/
theorem glueF_mem_ext (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    S.glueF hf hDf hAPS ∈ C.extKernelMinus := by
  refine ⟨S.glueF_mem_minus hf hDf hAPS, S.glueF_dirac hf hDf hAPS, fun i hi => ?_⟩
  have hs : S.ε / 64 < S.ε := by linarith [S.ε_pos]
  obtain ⟨sE, sO⟩ := S.glueF_slices hf hDf hAPS hs
  obtain ⟨e1, e2⟩ := C.endCoef_eq_exp (-1) (Or.inl ⟨S.glueF_mem_minus hf hDf hAPS, rfl⟩)
    (S.glueF_dirac hf hDf hAPS) i S.ε_pos one_pos
  obtain ⟨z1, z2⟩ := S.neckCoef_eq_zero hf hDf i (hAPS i hi) S.mem_J
  refine ⟨?_, ?_⟩
  · unfold CylindricalEnd.evenCoef
    rw [e1, sE, eoTuple_evenCoef]
    unfold serA
    rw [z1, zero_mul, zero_mul]
  · unfold CylindricalEnd.oddCoef
    rw [e2, sO, eoTuple_oddCoef]
    unfold serB
    rw [z2, zero_mul, zero_mul]

end IsoElongation

end GlueKernel

end IndexTheory

end
