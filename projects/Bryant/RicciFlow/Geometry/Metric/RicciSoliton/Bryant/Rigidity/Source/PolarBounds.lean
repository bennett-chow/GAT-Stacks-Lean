/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetAlgebra
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-! # Finite derivative estimates at the actual radial parameters

The directions appearing in the parameter of a Cartesian point all lie on the
compact unit sphere. Thus all angular derivatives of a smooth degree-zero
coefficient there are bounded, independently of the potential radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint
local notation "L∞" => comap (norm : Cart → ℝ) atTop

namespace JetBoundAlong
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : Cart → E} {n : ℕ} {u : E → F}

theorem points_congr (h : JetBoundAlong p n u) (he : p =ᶠ[L∞] q) : JetBoundAlong q n u := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, (hm.and he).mono fun x ⟨hx, hpx⟩ => hpx ▸ hx⟩

/-- A field smooth near a compact set has bounded derivatives on every family in that set. -/
theorem of_eventually_mem_compact {K : Set E} (hK : IsCompact K)
    (hp : ∀ᶠ x in L∞, p x ∈ K) (hs : ∀ y ∈ K, ContDiffAt ℝ ∞ u y) : JetBoundAlong p n u := by
  apply of_orders
  intro j _
  have hc : ContinuousOn (fun y : E => ‖iteratedFDeriv ℝ j u y‖) K :=
    fun y hy => ((hs y hy).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨L, hL⟩ := hK.bddAbove_image hc
  apply (PolynomialSize.const L).of_le
  filter_upwards [hp] with x hx
  exact (hL ⟨_, hx, rfl⟩).trans (le_abs_self _)

/-- A coordinate projection has only a value and a constant first derivative. -/
theorem continuousLinearMap (A : E →L[ℝ] F) (h : PolynomialSize (A ∘ p)) :
    JetBoundAlong p n A := by
  cases n with
  | zero => exact zero_iff.mpr h
  | succ k =>
    apply succ_of_fderiv h
    have he : _root_.fderiv ℝ A = fun _ : E => A := funext fun _ => A.fderiv
    rw [he]
    exact const A

end JetBoundAlong

namespace NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem radialParameter_fst_bounds (n : ℕ) :
    JetBoundAlong radialParameter n (Prod.fst : ℝ × Cart → ℝ) :=
  JetBoundAlong.continuousLinearMap (ContinuousLinearMap.fst ℝ ℝ Cart) PolynomialSize.radius

theorem radialParameter_snd_bounds (n : ℕ) :
    JetBoundAlong radialParameter n (Prod.snd : ℝ × Cart → Cart) := by
  apply JetBoundAlong.continuousLinearMap (ContinuousLinearMap.snd ℝ ℝ Cart)
  apply (PolynomialSize.const (1 : ℝ)).of_le
  filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
  change ‖radialDirection x‖ ≤ ‖(1 : ℝ)‖
  simp [norm_radialDirection hx]

/-- Inserting the angle of the product argument preserves bounded angular jets on
the unit sphere. The radial parameter of a Cartesian exterior point lies there. -/
theorem angularCoefficient_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cart → F) (h : ∀ y ≠ 0, ContDiffAt ℝ ∞ u y) (n : ℕ) :
    JetBoundAlong radialParameter n (fun p : ℝ × Cart => u p.2) := by
  let V := ({0} : Set Cart)ᶜ
  let U := (Prod.snd : ℝ × Cart → Cart) ⁻¹' V
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  refine (radialParameter_snd_bounds n).comp (V := V) (U := U) ?_ (hV.preimage continuous_snd) hV
    contDiff_snd.contDiffOn (fun y hy => (h y hy).contDiffWithinAt) (fun _ hy => hy) ?_
  · apply JetBoundAlong.of_eventually_mem_compact (isCompact_sphere (0 : Cart) 1)
    · filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
      simpa [radialParameter, Function.comp_def, Metric.mem_sphere, dist_zero_right] using
        norm_radialDirection hx
    · intro y hy
      apply h
      have hn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
      exact norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  · filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
    change radialDirection x ≠ 0
    exact norm_ne_zero_iff.mp ((norm_radialDirection hx).symm ▸ one_ne_zero)

theorem polarTangent_bounds (v : Cart) (n : ℕ) :
    JetBoundAlong radialParameter n (fun p : ℝ × Cart => polarTangent p.2 v) :=
  angularCoefficient_bounds _ (fun _ hy => polarTangent_smoothAt v hy) n

theorem polarPoint_bounds (n : ℕ) : JetBoundAlong radialParameter n polarPoint := by
  have hν (y : Cart) (hy : y ≠ 0) : ContDiffAt ℝ ∞ radialDirection y :=
    ((contDiffAt_norm (n := ∞) ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
  apply (radialParameter_fst_bounds n).bilinear (angularCoefficient_bounds _ hν n)
    (ContinuousLinearMap.lsmul ℝ ℝ)
  filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
  have hn := norm_radialDirection hx
  exact ⟨contDiffAt_fst, (hν _ (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))).comp _ contDiffAt_snd⟩

theorem inv_time_bounds (n : ℕ) :
    JetBoundAlong radialParameter n (fun p : ℝ × Cart => 1 / p.1) := by
  let V := Ioi (0 : ℝ)
  let U := (Prod.fst : ℝ × Cart → ℝ) ⁻¹' V
  apply (radialParameter_fst_bounds n).comp (q := Prod.fst) (v := fun t => 1 / t)
    (V := V) (U := U) _ (isOpen_Ioi.preimage continuous_fst) isOpen_Ioi contDiff_fst.contDiffOn
    (fun y hy => (contDiffAt_const.div contDiffAt_id (ne_of_gt hy)).contDiffWithinAt)
    (fun _ hy => hy) (tendsto_comap.eventually_gt_atTop (0 : ℝ))
  apply JetBoundAlong.of_orders
  intro j _
  apply (PolynomialSize.const (j.factorial : ℝ)).of_le
  filter_upwards [tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx
  change ‖iteratedFDeriv ℝ j (fun y : ℝ => 1 / y) ‖x‖‖ ≤ ‖(j.factorial : ℝ)‖
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he := iteratedDerivWithin_one_div (𝕜 := ℝ) j isOpen_univ (mem_univ ‖x‖)
  rw [iteratedDerivWithin_univ] at he
  rw [he, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) _)]
  exact zpow_le_one_of_nonpos₀ hx (by omega)

/-- The coordinate construction lands on exactly the original Cartesian point. -/
theorem bounds_comp_polarPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : NormalEndChart g f) {u : Cart → F} {n : ℕ} (h : JetBoundAlong id n u)
    (hs : ContDiffOn ℝ ∞ u C.chart.source) :
    JetBoundAlong radialParameter n (u ∘ polarPoint) := by
  let U : Set (ℝ × Cart) := {p | C.start < p.1 ∧ p.2 ≠ 0}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isClosed_singleton.isOpen_compl.preimage
      (continuous_snd : Continuous (Prod.snd : ℝ × Cart → Cart)))
  refine (polarPoint_bounds n).comp (U := U) (V := C.chart.source) ?_ hU C.chart.open_source
    (fun _ hp => (polarPoint_smoothAt hp.2).contDiffWithinAt) hs
    (fun _ hp => C.polarPoint_mem hp.1 hp.2) ?_
  · apply h.points_congr
    filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (polarPoint_radialParameter hx).symm
  · filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
    have hn := norm_radialDirection (C.start_pos.trans hx)
    exact ⟨hx, norm_ne_zero_iff.mp (hn ▸ one_ne_zero)⟩

end NormalEndChart
end BryantBlueprint
