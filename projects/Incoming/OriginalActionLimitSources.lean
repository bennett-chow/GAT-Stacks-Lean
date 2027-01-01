/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
import OriginalKilledActionSources

/-! # Data approximation and the increasing domains -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


/-- The common ambient hypotheses and the two interior identities on one domain. -/
def nativeKilledTrial (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (u : ℝ → M → ℝ) (s c K V B : ℝ) : Prop :=
    IsCompact (domain ρ l) ∧ RegularLevel (E := E) ρ l ∧
    let ν := volume.restrict (Ioo s c)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let μ := fun t => (m t).restrict (domain ρ l)
    let R := fun t => metricScalarAt (g t)
    let C := fun t x => R t x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let F := fun t => ∫ x, C t x ∂m t
    let Y := fun t => ∫ x, u t x ^ 2 ∂μ t
    let G := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂μ t
    let U := fun t => ∫ x, R t x * u t x ^ 2 ∂μ t
    let W := fun t => ∫ x, 2 * ricciTensor (g t) x (gradFun (g t) (u t) x)
      (gradFun (g t) (u t) x) - R t x * normGradSqFun (g t) (u t) x ∂μ t
    let Z := fun t => ∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 ∂μ t
    let H := fun t => tensorSq (g t) (hermitianHessian (g t) (u t))
    let J := fun t => ∫ x, H t x ∂μ t
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧ IsFiniteMeasure (m t) ∧
      (m t).real univ ≤ V ∧ Integrable (C t) (m t) ∧ (∀ᵐ x ∂μ t, -K ≤ R t x) ∧
      AEStronglyMeasurable (u t) (μ t) ∧ (∀ᵐ x ∂μ t, |u t x| ≤ B) ∧
      nativeDirichletApproximation (g t) ρ l (u t)) ∧
    Integrable F ν ∧ Integrable G ν ∧ Integrable Z ν ∧ AEStronglyMeasurable Y ν ∧
    AEStronglyMeasurable U ν ∧ AEStronglyMeasurable W ν ∧ AEStronglyMeasurable J ν ∧
    nativeInteriorDissipation s c Y (fun t => 2 * G t + U t) ∧
    nativeInteriorDissipation s c G (fun t => 2 * Z t - W t)

/-- At fixed domain take the data limit. Then take the domain limit away from
the null set omitted by the exhaustion. Both use the original pointwise Hessians. -/
def nativeExhaustedHermitianContract (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ)
    (u : ℕ → ℕ → ℝ → M → ℝ) (v : ℕ → ℝ → M → ℝ)
    (f : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V B : ℝ), s < c → 0 ≤ K → 0 ≤ V →
    let ν := volume.restrict (Ioo s c)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let Ω := fun j => domain (ρ j) (l j)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let F := fun t => ∫ x, C t x ∂m t
    let J := fun x : M => (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    let H := fun t x => rowHermitianSquare (g t) (f t) x (J x)
    (∀ j n, nativeKilledTrial g (ρ j) (l j) (u j n) s c K V B) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂(m t).restrict (Ω j), ∀ P Q : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun n => hessFun (g t) (u j n t) x P Q) atTop
        (𝓝 (hessFun (g t) (v j t) x P Q))) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂m t, (∀ᶠ j in atTop, x ∈ Ω j) ∧ ∀ P Q : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun (g t) (v j t) x P Q) atTop (𝓝 (hessFun (g t) (f t) x P Q))) →
    let A := (1 + K * (c - s)) * (V * B ^ 2) / 2
    let D := A + (c - s) * B ^ 2 * ∫ t, F t ∂ν
    ∀ a b : ℝ, s < a → a < b → b < c →
      nativeActionBound (volume.restrict (Icc a b)) m H (D / (2 * (a - s)))

omit [T2Space M] [SigmaCompactSpace M] in
private lemma jet_limit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : M → ℝ) (v : ℕ → M → ℝ) (x : M)
    (hh : ∀ Y Z : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun g (v j) x Y Z) atTop (𝓝 (hessFun g u x Y Z))) :
    Tendsto (fun j => tensorSq g (hermitianHessian g (v j)) x)
      atTop (𝓝 (tensorSq g (hermitianHessian g u) x)) := by
  have hh' (Y Z : TangentSpace 𝓘(ℝ, E) x) :
      Tendsto (fun j => hermitianHessian g (v j) x Y Z)
        atTop (𝓝 (hermitianHessian g u x Y Z)) := by
    simp only [hermitianHessian_apply]
    exact ((hh _ _).add (hh _ _)).div_const _
  unfold tensorSq tensorPair
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hh' _ _).mul (hh' _ _)

private lemma extend_action {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure X) (Ω : Set X) (hΩ : MeasurableSet Ω)
    (F : Y → X → ℝ) (B : ℝ)
    (h : nativeActionBound ν (fun t => (μ t).restrict Ω) F B) :
    nativeActionBound ν μ (fun t => Ω.indicator (F t)) B := by
  obtain ⟨w, hi, hb, hw⟩ := h
  refine ⟨w, hi, hb, ?_⟩
  filter_upwards [hw] with t ht
  refine ⟨(integrable_indicator_iff hΩ).mpr ht.1, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' hΩ).mp ht.2.1] with x hx
    by_cases hmem : x ∈ Ω
    · rw [indicator_of_mem hmem]
      exact hx hmem
    rw [indicator_of_notMem hmem]
  rw [integral_indicator hΩ]
  exact ht.2.2

private lemma trial_bound (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (u : ℝ → M → ℝ)
    {s c K V B a b : ℝ} (hsc : s < c) (hk : 0 ≤ K) (hv : 0 ≤ V)
    (ha : s < a) (hab : a < b) (hb : b < c)
    (h : nativeKilledTrial g ρ l u s c K V B) :
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let F := fun t => ∫ x, C t x ∂m t
    let A := (1 + K * (c - s)) * (V * B ^ 2) / 2
    let D := A + (c - s) * B ^ 2 * ∫ t in Ioo s c, F t
    nativeActionBound (volume.restrict (Icc a b)) (fun t => (m t).restrict (domain ρ l))
      (fun t => tensorSq (g t) (hermitianHessian (g t) (u t))) (D / (2 * (a - s))) := by
  intro m C F A D
  obtain ⟨hd, hr, ht, hf, hg, hz, hym, hum, hwm, hjm, hY, hG⟩ := h
  obtain ⟨hi, hj, _, hD⟩ := native_killed_hermitian g ρ l hd hr u s c K V B hsc hk hv
    ht hf hg hz hym hum hwm hjm hY hG
  have hs : Icc a b ⊆ Ioo s c := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hμ := Measure.restrict_mono (μ := volume) hs le_rfl
  refine ⟨_, hj.mono_measure hμ, hD a b ha hab hb, ?_⟩
  filter_upwards [ae_mono hμ hi] with t h
  exact ⟨h, Eventually.of_forall (tensorSq_nonneg _ _), le_rfl⟩

/-- The same constant survives both limits. No diagonal sequence is needed. -/
theorem native_exhausted_hermitian (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeExhaustedHermitianContract g := by
  intro ρ l u v f s c K V B hsc hk hv ν m Ω C F J H hu hdata hdom A D a b ha hab hb
  let τ := volume.restrict (Icc a b)
  have hs : Icc a b ⊆ Ioo s c := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hμ : τ ≤ ν := Measure.restrict_mono hs le_rfl
  let P := fun j t => tensorSq (g t) (hermitianHessian (g t) (v j t))
  have hP (j : ℕ) : nativeActionBound τ (fun t => (m t).restrict (Ω j)) (P j)
      (D / (2 * (a - s))) := by
    let Q := fun n t => tensorSq (g t) (hermitianHessian (g t) (u j n t))
    refine native_action_limit τ _ Q _ _ (fun n =>
      trial_bound g (ρ j) (l j) (u j n) hsc hk hv ha hab hb (hu j n)) ?_
    filter_upwards [ae_mono hμ (hdata j)] with t ht
    filter_upwards [ht] with x hx
    exact jet_limit (g t) (v j t) (fun n => u j n t) x hx
  have hK : ∀ᵐ t ∂ν, IsKahler (g t) := (hu 0 0).2.2.1.mono fun _ h => h.1
  have hΩ (j : ℕ) : MeasurableSet (Ω j) := (hu j 0).1.measurableSet
  refine native_action_limit τ m (fun j t => (Ω j).indicator (P j t)) H _
    (fun j => extend_action τ m (Ω j) (hΩ j) _ _ (hP j)) ?_
  filter_upwards [ae_mono hμ hdom, ae_mono hμ hK] with t ht hkg
  filter_upwards [ht] with x hx
  have hJ : H t x = tensorSq (g t) (hermitianHessian (g t) (f t)) x :=
    (native_dirichlet_action (g t) hkg (f t) x).1
  rw [hJ]
  refine (jet_limit (g t) (f t) (fun j => v j t) x hx.2).congr' ?_
  filter_upwards [hx.1] with j hj
  exact (indicator_of_mem hj (P j t)).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_exhausted_hermitian))

end DifferentialGeometry.PDE.RicciFlow
end
