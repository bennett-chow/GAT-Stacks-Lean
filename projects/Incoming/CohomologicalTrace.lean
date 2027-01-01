/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CohomologicalTraceInputs

/-! # The signed trace integral at a fixed implicit step -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm)

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem swap {d : ℕ} (S : Form E G (2 * d)) (χ : Form E G 2) :
    wedge S χ = castForm (by omega) (wedge χ S) := by
  have he := wedge_comm S χ
  have eq : (-1 : ℝ) ^ (2 * d * 2) = 1 := by rw [Nat.mul_assoc, pow_mul]; norm_num
  rw [eq, one_smul] at he
  exact he

/-- Integrate the physical trace first, then remove the exact curvature
and the exact change of the metric in that order. -/
theorem cohomological_trace {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (A χ : Form E G 2) : CohomologicalTrace b A χ := by
  intro hd hb ha hc g R kg inv u ψ hu hψ
  borelize E
  let : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let formG := canonicalFundamentalForm g
  let W := formWedgePow formG d
  have hw : exteriorDerivative W = 0 := exteriorDerivative_formWedgePow kg.2 d
  have red : topIntegral b (castForm (by omega) (wedge R W)) = traceIntersection b A χ := by
    have zero : topIntegral b (castForm (by omega)
        (wedge (manifoldDdc J ψ ψ.contMDiff) W)) = 0 :=
      topIntegral_castForm_exteriorDerivative_wedge_eq_zero b
        (manifoldDc J ψ ψ.contMDiff) hw (by omega) isCompact_univ
        (fun x hx => (hx (mem_univ x)).elim)
    rw [hψ, add_wedge, castForm_add,
      topIntegral_add b _ _ isCompact_univ isCompact_univ
        (fun x hx => (hx (mem_univ x)).elim) (fun x hx => (hx (mem_univ x)).elim),
      zero, add_zero]
    have e := CompactCohomologicalMass.topIntegral_pow_add_exact
      (by omega : 2 * d + 2 = 2 * (d + 1)) b A ha (manifoldDc J u u.contMDiff) χ hc
    change topIntegral b (castForm _ (wedge
      (formWedgePow (A + manifoldDdc J u u.contMDiff) d) χ)) = _ at e
    rw [← hu, swap, castForm_castForm] at e
    exact e
  obtain ⟨fin, eq⟩ := NativePhysicalEnergyIntegral.integral_mul_complexTrace
    hd g R kg.1 inv b hb 1 (HasCompactSupport.of_compactSpace _)
  have one (α : Form E G (2 * (d + 1))) : (1 : C^∞⟮I, G; ℝ⟯) • α = α := by
    ext x v
    exact one_mul (α x v)
  rw [one, red] at eq
  change Integrable (fun x => 1 * complexTrace g R x) (vol g) at fin
  change (∫ x, 1 * complexTrace g R x ∂vol g) = _ at eq
  simp only [one_mul] at fin eq
  have id : realTrace g R = fun x => 2 * complexTrace g R x :=
    funext (realTrace_eq_two_mul g R)
  rw [id, integral_const_mul, eq]
  exact ⟨fin.const_mul _, rfl⟩

/-- The signed trace integral vanishes by continuity of one intersection
polynomial. Neither smooth convergence nor bounded potentials enter. -/
theorem vanishing_trace {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (A H χ : Form E G 2) : VanishingTrace b A H χ := by
  intro hd hb ha hh hc zero δ small g R kg inv exacts
  borelize E
  have eq (j : ℕ) : Integrable (realTrace (g j) (R j)) (vol (g j)) ∧
      (∫ x, realTrace (g j) (R j) x ∂vol (g j)) =
        2 * ((d.factorial : ℝ)⁻¹ * traceIntersection b (A + δ j • H) χ) := by
    obtain ⟨u, ψ, hu, hψ⟩ := exacts j
    have closed : exteriorDerivative (A + δ j • H) = 0 := by
      rw [DifferentialGeometry.DifferentialForm.exteriorDerivative_add,
        DifferentialGeometry.DifferentialForm.exteriorDerivative_smul, ha, hh, smul_zero, add_zero]
    exact cohomological_trace b _ χ hd hb closed hc (g j) (R j) (kg j) (inv j) u ψ hu hψ
  have cont : Continuous (fun s : ℝ => traceIntersection b (A + s • H) χ) := by
    have aux := AffineBackgroundMass.continuous_topIntegral_pow_sum
      (by omega : 2 * d + 2 = 2 * (d + 1)) b ![A, H]
      ![(fun _ : ℝ => (1 : ℝ)), id] (by
        intro i
        fin_cases i
        · exact continuous_const
        · exact continuous_id) χ
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, one_smul,
      traceIntersection] using aux
  have lim := ((cont.tendsto 0).comp small).const_mul (d.factorial : ℝ)⁻¹
  have fin := lim.const_mul (2 : ℝ)
  simp only [zero_smul, add_zero, zero, mul_zero] at fin
  exact ⟨fun j => (eq j).1, fin.congr' (Eventually.of_forall fun j => (eq j).2.symm)⟩

end MMPCheck.Projective
end
