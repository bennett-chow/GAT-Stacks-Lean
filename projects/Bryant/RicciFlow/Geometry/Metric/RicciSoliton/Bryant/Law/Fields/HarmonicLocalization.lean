/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CutoffGraphEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactForcingSolution

/-! # Exact interior energy estimate for compact-forcing weak solutions -/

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
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) (h : PositiveSolitonChart g f)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weak equation admits arbitrary Sobolev tests in its zero-boundary form domain. -/
theorem compactDataSolution_graphTest (P : D) {T : G} (hT : T ∈ F.dirichletGraph f univ) :
    inner ℝ (compactDataSolution F h P).2 T.2 = -inner ℝ (F.valueL2 f P) T.1 := by
  let Z := compactDataSolution F h P
  let L := fun T : G => inner ℝ Z.2 T.2
  let R := fun T : G => -inner ℝ (F.valueL2 f P) T.1
  have hL : Continuous L := continuous_const.inner continuous_snd
  have hR : Continuous R := (continuous_const.inner continuous_fst).neg
  apply closure_minimal (t := {T | L T = R T}) _ (isClosed_eq hL hR) hT
  rintro _ ⟨W, rfl⟩
  exact (compactDataSolution_test F h P W).trans (congrArg Neg.neg (F.inner_valueL2 f P W).symm)

/-- When the source vanishes on the cutoff support, the localized weak energy
equals exactly the squared norm of the zeroth-order Leibniz term. -/
theorem compactDataSolution_local_energy (χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ)
    (P : D) (hP : ∀ x, χ x ≠ 0 → P.val x = 0) :
    let Z := compactDataSolution F h P
    ‖(cutGraph F χ hχ Z).2‖ = ‖cutoffGradientL2 F χ hχ Z.1‖ := by
  let Z := compactDataSolution F h P
  have hZ := compactDataSolution_mem F h P
  let η := χ*χ
  have hη : HasCompactSupport η := hχ.mul_left
  have hEq := compactDataSolution_graphTest F h P (cutGraph_mem F f η hη hZ)
  have hi : inner ℝ (F.valueL2 f P) (cutGraph F η hη Z).1 = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    have hp := (F.weightedCoords_memLp f P.val (dirichletTestFields_hasCompactSupport P)).coeFn_toLp
    filter_upwards [cutoffL2_apply η hη Z.1, hp] with x hx hz
    change inner ℝ (F.valueL2 f P x) (cutoffL2 η hη Z.1 x) = 0
    rw [hx]
    change inner ℝ (F.valueL2 f P x) ((χ x * χ x) • Z.1 x) = 0
    by_cases hcx : χ x = 0
    · simp [hcx]
    · rw [MeasurableTangentFrame.valueL2, hz, hP x hcx]
      have hzero : F.coords x 0 = 0 := by ext i; exact (g.inner x (F.vec i x)).map_zero
      rw [hzero, smul_zero, inner_zero_left]
  rw [hi, neg_zero] at hEq
  have E := cutGraph_energy F f χ hχ hZ
  change ‖(cutGraph F χ hχ Z).2‖ ^ 2 =
    inner ℝ Z.2 (cutGraph F η hη Z).2 + ‖cutoffGradientL2 F χ hχ Z.1‖ ^ 2 at E
  rw [hEq, zero_add] at E
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp E

end BryantBlueprint
