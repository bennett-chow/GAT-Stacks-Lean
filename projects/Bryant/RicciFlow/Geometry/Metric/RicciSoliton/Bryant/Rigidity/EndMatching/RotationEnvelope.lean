/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationJets

/-! # A common rotation estimate for all unit slots on the exterior -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

/-- A finite family of exponentially controlled scalar jets admits common constants at each
fixed order, without a common-rate assumption for different derivative orders. -/
theorem uniform_shellJetDecay_finset {ι : Type*} (I : Finset ι) (u : ι → E → ℝ)
    (hu : ∀ i ∈ I, ShellJetDecay (u i)) (n : ℕ) :
    ∃ K > 0, ∃ a > 0, ∃ S : ℝ, ∀ i ∈ I, ∀ x : E, S < ‖x‖ → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (u i) x‖ ≤ K * Real.exp (-a * ‖x‖) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, 0, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨K, hK, a, ha, S, hS⟩ := hu i (Finset.mem_insert_self ..) n
    obtain ⟨L, hL, b, hb, T, hT⟩ := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    refine ⟨max K L, hK.trans_le (le_max_left ..), min a b, lt_min ha hb, max S T, ?_⟩
    intro l hl x hx j hj
    rcases Finset.mem_insert.mp hl with rfl | hl
    · apply (hS x ((le_max_left ..).trans_lt hx) j hj).trans
      gcongr
      · exact le_max_left ..
      · exact min_le_left ..
    · apply (hT _ hl x ((le_max_right ..).trans_lt hx) j hj).trans
      gcongr
      · exact le_max_right ..
      · exact min_le_right ..

/-- The six canonical rotations, evaluated in any two fixed Cartesian slots.
These strains are taken on the original metric in the normal-flow identification. -/
def SixRotationStrainJets (G : E → CartesianBilinear) : Prop :=
  ∀ i j : Fin 4, i < j → ∀ u v : E,
    ShellJetDecay (fun x => cartesianStrain G
      (fun y => planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) y) x u v)

/-- Strains and first radial derivatives are uniformly exponentially small when the
rotation plane and the tensor test slots vary over all unit vectors. -/
theorem SixRotationStrainJets.uniform_first {G : E → CartesianBilinear}
    (h : SixRotationStrainJets G) (hG : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ G x) :
    ∃ K > 0, ∃ b > 0, ∀ᶠ x in ∞₄, ∀ a c u v : E,
      ‖a‖ = 1 → ‖c‖ = 1 → ‖u‖ = 1 → ‖v‖ = 1 →
      ‖rotationStrainForm G x (planeGenerator a c) u v‖ ≤ K * Real.exp (-b * ‖x‖) ∧
      ‖rotationStrainDerivative G x (NormalEndChart.radialDirection x)
        (planeGenerator a c) u v‖ ≤ K * Real.exp (-b * ‖x‖) := by
  let P := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let F := fun q : P × Fin 4 × Fin 4 => fun x : E =>
    cartesianStrain G (planeGenerator (e q.1.val.1) (e q.1.val.2)) x (e q.2.1) (e q.2.2)
  obtain ⟨K, hK, a, ha, S, hS⟩ := uniform_shellJetDecay_finset Finset.univ F
    (fun q _ => h _ _ q.1.property _ _) 1
  refine ⟨256 * K, by positivity, a, ha, ?_⟩
  have hN : Tendsto (norm : E → ℝ) ∞₄ atTop := tendsto_comap
  filter_upwards [hG, hN.eventually (eventually_gt_atTop S),
    hN.eventually (eventually_gt_atTop 0)] with x hGx hx hx₀
  intro l m u v hl hm hu hv
  let d := K * Real.exp (-a * ‖x‖)
  have hd : 0 ≤ d := mul_nonneg hK.le (Real.exp_pos _).le
  let θ := NormalEndChart.radialDirection x
  have hθ : ‖θ‖ = 1 := NormalEndChart.norm_radialDirection hx₀
  have h₀ (i j : Fin 4) (hij : i < j) (k l : Fin 4) :
      ‖rotationStrainForm G x (planeGenerator (e i) (e j)) (e k) (e l)‖ ≤ d := by
    rw [rotationStrainForm_eq G (hGx.differentiableAt (by simp))]
    simpa only [norm_iteratedFDeriv_zero] using
      hS (⟨(i, j), hij⟩, k, l) (by simp) x hx 0 (by decide)
  have h₁ (i j : Fin 4) (hij : i < j) (k l : Fin 4) :
      ‖rotationStrainDerivative G x θ (planeGenerator (e i) (e j)) (e k) (e l)‖ ≤ d := by
    rw [rotationStrainDerivative_eq G hGx]
    let q : P × Fin 4 × Fin 4 := (⟨(i, j), hij⟩, k, l)
    apply ((fderiv ℝ (F q) x).le_opNorm θ).trans
    rw [hθ, mul_one]
    simpa only [norm_iteratedFDeriv_one] using hS q (by simp) x hx 1 le_rfl
  have hV := norm_plane_tensor_le_of_basis _ hd h₀ l m u v hl hm hu hv
  have hD := norm_plane_tensor_le_of_basis _ hd h₁ l m u v hl hm hu hv
  exact ⟨hV.trans_eq (by dsimp [d]; ring), hD.trans_eq (by dsimp [d]; ring)⟩

end BryantBlueprint
