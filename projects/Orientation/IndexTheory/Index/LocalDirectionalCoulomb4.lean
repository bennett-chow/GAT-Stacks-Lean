import IndexTheory.Index.DirectionalCoulombCoercivity4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.LocalDirectionalCoulomb4
open Set Filter MeasureTheory FlatCoulombEnergy4
  CoulombPrincipalSymbol4 MetricComplexTwoForm4 DirectionalCoulombCoercivity4
open scoped ContDiff Topology BigOperators

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
variable (dirs : Fin 4 → EuclideanSpace ℝ (Fin d))

/-- Continuity and agreement with the exact flat Coulomb coefficients at one
point produce a neighborhood and one lower-estimate constant before all C2
compactly supported covector fields. No lower estimate is a hypothesis. -/
theorem exists_local_coercivity
    {Ω : Set X} (hΩ : IsOpen Ω) (p : X) (hp : p∈Ω)
    (A : Fin 4 → X → R4 →L[ℝ] ℝ) (B : Fin 4 → X → R4 →L[ℝ] C6)
    (a₀ : X → R4 →L[ℝ] ℝ) (b₀ : X → R4 →L[ℝ] C6)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hB : ∀ i, ContinuousOn (B i) Ω)
    (ha₀ : ContinuousOn a₀ Ω) (hb₀ : ContinuousOn b₀ Ω)
    (hAp : ∀ i, A i p=deltaCoefficient i) (hBp : ∀ i, B i p=plusCoefficient i) :
    ∃ r : ℝ, 0<r ∧ Metric.ball p r ⊆ Ω ∧ ∃ C : ℝ, 0≤C ∧
      ∀ u : X → R4, ContDiff ℝ 2 u → HasCompactSupport u →
        tsupport u ⊆ Metric.ball p r →
        (∫ x, ∑ i, ‖fderiv ℝ u x (dirs i)‖^2) ≤
          12*(∫ x, ‖operator dirs A B a₀ b₀ u x‖^2)+12*C^2*(∫ x, ‖u x‖^2) := by
  let C := ‖a₀ p‖+‖b₀ p‖+1
  have hC : 0≤C := by dsimp [C]; positivity
  have hAs : ∀ᶠ x in 𝓝 p, ∀ i, ‖A i x-deltaCoefficient i‖<(1/12:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    apply (((hA i p hp).continuousAt (hΩ.mem_nhds hp)).sub continuousAt_const).norm.eventually_lt continuousAt_const
    change ‖A i p-deltaCoefficient i‖<(1/12:ℝ)
    rw [hAp i,sub_self,norm_zero]
    norm_num
  have hBs : ∀ᶠ x in 𝓝 p, ∀ i, ‖B i x-plusCoefficient i‖<(1/12:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    apply (((hB i p hp).continuousAt (hΩ.mem_nhds hp)).sub continuousAt_const).norm.eventually_lt continuousAt_const
    change ‖B i p-plusCoefficient i‖<(1/12:ℝ)
    rw [hBp i,sub_self,norm_zero]
    norm_num
  have has : ∀ᶠ x in 𝓝 p, ‖a₀ x‖<C := by
    apply ((ha₀ p hp).continuousAt (hΩ.mem_nhds hp)).norm.eventually_lt continuousAt_const
    dsimp [C]
    linarith [norm_nonneg (b₀ p)]
  have hbs : ∀ᶠ x in 𝓝 p, ‖b₀ x‖<C := by
    apply ((hb₀ p hp).continuousAt (hΩ.mem_nhds hp)).norm.eventually_lt continuousAt_const
    dsimp [C]
    linarith [norm_nonneg (a₀ p)]
  have hall : ∀ᶠ x in 𝓝 p, x∈Ω ∧
      (∀ i, ‖A i x-deltaCoefficient i‖≤(1/12:ℝ)) ∧
      (∀ i, ‖B i x-plusCoefficient i‖≤(1/12:ℝ)) ∧ ‖a₀ x‖≤C ∧ ‖b₀ x‖≤C := by
    filter_upwards [hΩ.mem_nhds hp,hAs,hBs,has,hbs] with x hx hax hbx hzeroa hzerob
    exact ⟨hx,fun i => (hax i).le,fun i => (hbx i).le,hzeroa.le,hzerob.le⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hsub : Metric.ball p r ⊆ Ω := fun x hx => (hball x hx).1
  refine ⟨r,hr,hsub,C,hC,?_⟩
  intro u hu huc hus
  exact small_perturbation_coercivity dirs A B a₀ b₀
    (fun i => (hA i).mono hsub) (fun i => (hB i).mono hsub)
    (ha₀.mono hsub) (hb₀.mono hsub) C hC
    (fun x hx => (hball x hx).2.1) (fun x hx => (hball x hx).2.2.1)
    (fun x hx => (hball x hx).2.2.2) u hu huc hus

end IndexTheory.Index.LocalDirectionalCoulomb4
#lint- only unusedArguments simpNF synTaut
