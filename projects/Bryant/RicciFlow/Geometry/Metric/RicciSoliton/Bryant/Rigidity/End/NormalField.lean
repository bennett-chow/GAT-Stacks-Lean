/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.MixedTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Ray

/-! # Pulling corrected fields and their strain into the normal end chart

The pushforward, pullback and coordinate derivatives below refer to the same partial
diffeomorphism. The coefficients are defined on the open exterior and evaluated only
at points in its source.
-/

noncomputable section
open Bundle Manifold Filter Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback

namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- The pullback by the derivative of the partial diffeomorphism. -/
def chartField (W : (p : M) → TangentSpace I₄ p) (x : Euc 4) : Euc 4 :=
  VectorField.mpullback I₄ I₄ C.chart W x

omit [T3Space M] in
/-- Applying the coordinate differential returns the original field on the exterior. -/
theorem chartField_push (W : (p : M) → TangentSpace I₄ p) {x : Euc 4} (hx : x ∈ C.chart.source) :
    mfderiv I₄ I₄ C.chart x (C.chartField W x) = W (C.chart x) := by
  have h := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).isInvertible_mfderiv (by simp)
  exact (h.inverse_apply_eq.mp rfl).symm

omit [T3Space M] in
theorem chartField_smoothAt (W : Vec) {x : Euc 4} (hx : x ∈ C.chart.source) :
    ContDiffAt ℝ ∞ (C.chartField W) x := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mp
  exact (W.contMDiff (C.chart x)).mpullback_vectorField_preimage
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx))
    ((C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).isInvertible_mfderiv (by simp)) (by simp)

omit [T3Space M] in
/-- The radial coefficient used in mixed transport is the action on the actual potential. -/
theorem radialAction_eq_potential_action (W : Vec) {x : Euc 4} (hx : x ∈ C.chart.source) :
    radialFieldAction (C.chartField W) x = mvfderiv I₄ f (C.chart x) (W (C.chart x)) := by
  have h := C.gradient_chart hx (C.chartField W x)
  rw [C.chartField_push W hx, inner_gradFun] at h
  exact h.symm

omit [T3Space M] in
private theorem inverse_derivative_comp (x : Euc 4) (hx : x ∈ C.chart.source) (v : Euc 4) :
    mfderiv I₄ I₄ C.chart.symm (C.chart x) (mfderiv I₄ I₄ C.chart x v) = v := by
  have hL := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).mdifferentiableAt (by simp)
  have hR := C.chart.symm.mdifferentiableAt (by simp) (C.chart.map_source hx)
  have hc : (C.chart.symm ∘ C.chart : Euc 4 → Euc 4) =ᶠ[𝓝 x] id := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with z hz using C.chart.left_inv hz
  have H := mfderiv_comp_apply x hR hL v
  rw [hc.mfderiv_eq (I := I₄) (I' := I₄), mfderiv_id] at H
  exact H.symm

/-- Cartesian coordinate directions transported to the target using the inverse chart. -/
def chartDirection (v : Euc 4) : (p : M) → TangentSpace I₄ p :=
  VectorField.mpullback I₄ I₄ C.chart.symm (fun _ => v)

omit [T3Space M] in
theorem chartDirection_chart (v : Euc 4) {x : Euc 4} (hx : x ∈ C.chart.source) :
    C.chartDirection v (C.chart x) = mfderiv I₄ I₄ C.chart x v := by
  have hd := C.chart.symm.isLocalDiffeomorphAt I₄ I₄ ∞ (C.chart.map_source hx)
  have h := hd.isInvertible_mfderiv (by simp)
  exact h.inverse_apply_eq.mpr (C.inverse_derivative_comp x hx v).symm

omit [T3Space M] in
private theorem chartDirection_smoothAt (v : Euc 4) {y : M} (hy : y ∈ C.chart.target) :
    ContMDiffAt I₄ (ModelWithCorners.prod I₄ I₄) ∞ (T% (C.chartDirection v)) y := by
  let V : (p : Euc 4) → TangentSpace I₄ p := fun _ => v
  have hu := (contMDiffAt_vectorSpace_iff_contDiffAt (V := V) (x := C.chart.symm y)).mpr
    (contDiffAt_const (c := v) (n := ∞))
  exact hu.mpullback_vectorField_preimage
    (C.chart.symm.contMDiffOn.contMDiffAt (C.chart.symm.open_source.mem_nhds hy))
    ((C.chart.symm.isLocalDiffeomorphAt I₄ I₄ ∞ hy).isInvertible_mfderiv (by simp)) (by simp)

omit [T3Space M] in
private theorem bracket_chartDirection (W : Vec) (v : Euc 4) {x : Euc 4}
    (hx : x ∈ C.chart.source) :
    VectorField.mlieBracket I₄ W (C.chartDirection v) (C.chart x) =
      mfderiv I₄ I₄ C.chart x (-(fderiv ℝ (C.chartField W) x v)) := by
  let _ : IsManifold I₄ (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hy := C.chartDirection_smoothAt v (C.chart.map_source hx)
  have hp := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄)
    (W.contMDiff.mdifferentiable (by simp) (C.chart x)) (hy.mdifferentiableAt (by simp))
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx)) (by simp)
  have hv : C.chartField (C.chartDirection v) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    exact ((C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hy).isInvertible_mfderiv
      (by simp)).inverse_apply_eq.mpr (C.chartDirection_chart v hy)
  have hcongr := (EventuallyEq.rfl (f := C.chartField W)).mlieBracket_vectorField_eq
    (I := I₄) hv
  have hb : VectorField.mlieBracket I₄ (C.chartField W) (fun _ => v) x =
      -fderiv ℝ (C.chartField W) x v := by
    exact mlieBracket_const_model (fun y => C.chartField W y) v x
  exact ((C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).isInvertible_mfderiv
    (by simp)).inverse_apply_eq.mp (hp.trans (hcongr.trans hb))

/-- The genuine metric Lie derivative in the transported coordinates. No extension of
the global corrected field as an ambient Euclidean solution is needed. -/
theorem cartesianStrain_chartField (W : Vec) {x : Euc 4} (hx : x ∈ C.chart.source)
    (v z : Euc 4) :
    cartesianStrain C.gram (C.chartField W) x v z =
      lieDerivMetric g W (C.chart x) (mfderiv I₄ I₄ C.chart x v) (mfderiv I₄ I₄ C.chart x z) := by
  let Y := C.chartDirection v
  let Z := C.chartDirection z
  let H (p : M) := g.inner p (Y p) (Z p)
  have hY := (C.chartDirection_smoothAt v (C.chart.map_source hx)).mdifferentiableAt (by simp)
  have hZ := (C.chartDirection_smoothAt z (C.chart.map_source hx)).mdifferentiableAt (by simp)
  have he : H ∘ C.chart =ᶠ[𝓝 x] fun y => C.gram y v z := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, H, Y, Z, C.chartDirection_chart _ hy]
    rfl
  have hH : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) H (C.chart x) := by
    have htot : MDifferentiableAt I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ, ℝ))
        (fun p : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p (H p)) (C.chart x) :=
      MDifferentiableAt.clm_bundle_apply₂ (F₁ := Euc 4) (F₂ := Euc 4)
        (g.contMDiff.mdifferentiableAt (by simp)) hY hZ
    rw [mdifferentiableAt_totalSpace] at htot
    exact htot.2
  have hchain := mfderiv_comp_apply x hH (C.chart.mdifferentiableAt (by simp) hx) (C.chartField W x)
  rw [C.chartField_push W hx, mfderiv_eq_fderiv, he.fderiv_eq] at hchain
  have heq := lieDerivMetric_eq_deriv_sub_brackets g W hY hZ
  rw [C.chartDirection_chart v hx, C.chartDirection_chart z hx] at heq
  rw [C.bracket_chartDirection W v hx, C.bracket_chartDirection W z hx] at heq
  rw [directionalDeriv_eq] at heq
  change _ = mfderiv I₄ 𝓘(ℝ, ℝ) H (C.chart x) (W (C.chart x)) - _ - _ at heq
  rw [← hchain] at heq
  rw [heq]
  let B := C.gram x
  let D := fderiv ℝ (C.chartField W) x
  let d := fderiv ℝ (fun y => C.gram y v z) x (C.chartField W x)
  change d + B (D v) z + B v (D z) = d - B (-(D v)) z - B v (-(D z))
  simp

/-- Mixed transport for the intrinsic strain in the very same potential chart. -/
theorem mixed_strain_chartField (W : Vec) {x : Euc 4} (hx : x ∈ C.chart.source)
    (z : Euc 4) (hz : inner ℝ (radialDirection x) z = 0) :
    lieDerivMetric g W (C.chart x) (mfderiv I₄ I₄ C.chart x (radialDirection x))
        (mfderiv I₄ I₄ C.chart x z) =
      ‖x‖ * C.gram x (fderiv ℝ (angularField (C.chartField W)) x (radialDirection x)) z +
        (1 - metricScalarAt g (C.chart x))⁻¹ *
          fderiv ℝ (radialFieldAction (C.chartField W)) x z := by
  let a (y : Euc 4) := (1 - metricScalarAt g (C.chart y))⁻¹
  have hn : 0 < ‖x‖ := C.start_pos.trans ((C.source_iff x).mp hx)
  have hG := (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hν := differentiableAt_radialDirection hn
  have he : a =ᶠ[𝓝 x] fun y => C.gram y (radialDirection y) (radialDirection y) := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    have hn' := C.start_pos.trans ((C.source_iff y).mp hy)
    have hnorm : ‖radialDirection y‖ = 1 := by
      simp [radialDirection, norm_smul, hn'.ne']
    have h := C.radial_inner hy (radialDirection y)
    change C.gram y (radialDirection y) (radialDirection y) =
      a y * inner ℝ (radialDirection y) (radialDirection y) at h
    simpa only [real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] using h.symm
  have ha : DifferentiableAt ℝ a x := ((hG.clm_apply hν).clm_apply hν).congr_of_eventuallyEq he
  rw [← C.cartesianStrain_chartField W hx]
  apply cartesianStrain_mixed C.gram a _ hn hG ha
    ((C.chartField_smoothAt W hx).differentiableAt (by simp)) _ z hz
  filter_upwards [C.chart.open_source.mem_nhds hx] with y hy using C.radial_inner hy

end BryantBlueprint.NormalEndChart
