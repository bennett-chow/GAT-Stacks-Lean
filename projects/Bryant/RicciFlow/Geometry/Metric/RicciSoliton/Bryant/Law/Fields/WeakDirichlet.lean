/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EnergyMinimization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Weak vector Dirichlet existence on a soliton sublevel

Direct minimization of the weighted connection energy on compactly supported
smooth tangent fields constructs a weak solution of the inhomogeneous drift
equation in the energy completion on the open potential sublevel. A Cauchy
sequence of test fields represents that solution. The same sequence satisfies
all smooth compactly supported tests.
-/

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
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth localization of arbitrary forcing on a compact potential sublevel. -/
theorem NormalizedSmoothSoliton.exists_compact_forcing (h : NormalizedSmoothSoliton g f)
    (Q : Vec) (t : ℝ) :
    ∃ P : Vec, HasCompactSupport P ∧ ∀ x, f x ≤ t → P x = Q x := by
  let χ := fun x => (Real.smoothTransition (t + 1 - f x) : ℝ)
  have hχ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.sub f.contMDiff)
  let P := smoothSmul (I := I₄) χ hχ Q
  refine ⟨P, HasCompactSupport.of_support_subset_isCompact (h.compact_sublevels (t + 1)) ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hfx : t + 1 < f x := lt_of_not_ge hn
    apply hx
    change χ x • Q x = 0
    rw [show χ x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · intro x hx
    change χ x • Q x = Q x
    rw [show χ x = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- Weak Dirichlet solvability for `Δ_{-f}V = Q` on a domain where the forcing agrees with
compactly supported data. The representative is Cauchy in the zero-boundary energy norm. -/
theorem PositiveSolitonChart.exists_weak_vector_dirichlet_on (h : PositiveSolitonChart g f)
    (Q : Vec) (Ω : Set M) (hloc : ∃ P : Vec, HasCompactSupport P ∧ ∀ x ∈ Ω, P x = Q x) :
    ∃ U : ℕ → dirichletTestFields Ω,
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        vectorDirichletForm g f _ (U m - U n) (U m - U n) < ε) ∧
      ∀ W : dirichletTestFields Ω,
        Tendsto (fun n => vectorDirichletForm g f _ (U n) W) atTop
          (𝓝 (-∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x)
            ∂(riemannianVolumeMeasure I₄ M g))) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let ρ := fun x => Real.exp (f x)
  let b := vectorDirichletForm g f Ω
  let mass := fun U V : Vec => ∫ x, ρ x * g.inner x (U x) (V x) ∂μ
  let L : dirichletTestFields Ω →ₗ[ℝ] ℝ := {
    toFun := fun V => mass Q V.val
    map_add' := fun U V => by
      dsimp only [mass]
      rw [← integral_add
        (weighted_pairing_integrable g f Q U.val (dirichletTestFields_hasCompactSupport U))
        (weighted_pairing_integrable g f Q V.val (dirichletTestFields_hasCompactSupport V))]
      exact integral_congr_ae (.of_forall fun x => by
        change ρ x * g.inner x (Q x) (U.val x + V.val x) = _
        rw [map_add, mul_add])
    map_smul' := fun a V => by
      dsimp only [mass, RingHom.id_apply, smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by
        change ρ x * g.inner x (Q x) (a • V.val x) = _
        rw [map_smul, smul_eq_mul]
        ring) }
  have hs (U V : dirichletTestFields Ω) : b U V = b V U :=
    integral_congr_ae (.of_forall fun x => congrArg (ρ x * ·)
      (Finset.sum_congr rfl fun _ _ => g.symm x _ _))
  have hp (V : dirichletTestFields Ω) : 0 ≤ b V V :=
    integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g x _)
  obtain ⟨P, hP, hPQ⟩ := hloc
  have hlo (V : dirichletTestFields Ω) :
      -(2 * mass P P) ≤ b V V / 2 - (-L) V := by
    have hV := dirichletTestFields_hasCompactSupport V
    have htest : mass P V.val = L V := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change ρ x * g.inner x (P x) (V.val x) = ρ x * g.inner x (Q x) (V.val x)
      by_cases hx : x ∈ Ω
      · rw [hPQ x hx]
      · obtain ⟨K, _, hK, hZ⟩ := V.property
        have hzero := hZ x (fun hmem => hx (hK hmem))
        rw [hzero]
        simp
    let m := fun U V : Vec => fun x => ρ x * g.inner x (U x) (V x)
    have hnon : 0 ≤ ∫ x, (m V.val V.val x + 8 * m P V.val x) + 16 * m P P x ∂μ := by
      apply integral_nonneg
      intro x
      have hpt := metric_inner_self_nonneg g x (V.val x + (4 : ℝ) • P x)
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        g.symm x (V.val x) (P x)] at hpt
      change 0 ≤ m V.val V.val x + 8 * m P V.val x + 16 * m P P x
      dsimp only [m, ρ]
      nlinarith only [mul_nonneg (Real.exp_pos (f x)).le hpt]
    have hVI : Integrable (m V.val V.val) μ := weighted_pairing_integrable g f V.val V.val hV
    have hPI : Integrable (m P V.val) μ := weighted_pairing_integrable g f P V.val hV
    have hPPI : Integrable (m P P) μ := weighted_pairing_integrable g f P P hP
    have hsum : Integrable (fun x => m V.val V.val x + 8 * m P V.val x) μ :=
      hVI.add (hPI.const_mul 8)
    rw [integral_add hsum (hPPI.const_mul 16),
      integral_add hVI (hPI.const_mul 8), integral_const_mul, integral_const_mul] at hnon
    change 0 ≤ mass V.val V.val + 8 * mass P V.val + 16 * mass P P at hnon
    rw [htest] at hnon
    have hgap : mass V.val V.val ≤ 4 * b V V := h.weighted_vector_poincare V.val hV
    change _ ≤ _ / 2 - -(L V)
    linarith
  apply exists_energy_cauchy_weak_solution b (-L) hs hp
  exact ⟨-(2 * mass P P), fun _ ⟨V, hV⟩ => hV ▸ hlo V⟩

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.exists_weak_vector_dirichlet_on (h : NormalizedSmoothSoliton g f)
    (Q : Vec) (Ω : Set M) (hloc : ∃ P : Vec, HasCompactSupport P ∧ ∀ x ∈ Ω, P x = Q x) :
    ∃ U : ℕ → dirichletTestFields Ω,
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        vectorDirichletForm g f _ (U m - U n) (U m - U n) < ε) ∧
      ∀ W : dirichletTestFields Ω,
        Tendsto (fun n => vectorDirichletForm g f _ (U n) W) atTop
          (𝓝 (-∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x)
            ∂(riemannianVolumeMeasure I₄ M g))) :=
  h.toChart.exists_weak_vector_dirichlet_on Q Ω hloc

/-- Weak solvability on a potential sublevel for arbitrary smooth forcing. -/
theorem NormalizedSmoothSoliton.exists_weak_vector_dirichlet (h : NormalizedSmoothSoliton g f)
    (Q : Vec) (t : ℝ) :
    ∃ U : ℕ → dirichletTestFields {x : M | f x < t},
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        vectorDirichletForm g f _ (U m - U n) (U m - U n) < ε) ∧
      ∀ W : dirichletTestFields {x : M | f x < t},
        Tendsto (fun n => vectorDirichletForm g f _ (U n) W) atTop
          (𝓝 (-∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x)
            ∂(riemannianVolumeMeasure I₄ M g))) := by
  obtain ⟨P, hp, hpq⟩ := h.exists_compact_forcing Q t
  exact h.exists_weak_vector_dirichlet_on Q _ ⟨P, hp, fun x hx => hpq x hx.le⟩

end BryantBlueprint
