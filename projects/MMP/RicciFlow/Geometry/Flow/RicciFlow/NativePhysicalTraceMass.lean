/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion
import RicciFlow.Analysis.Complex.TerminalPhysicalVolume

/-! # The mixed trace on the actual open Riemannian manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open ComplexManifold ComplexManifold.PotentialCurrent
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Convert compact top-form mass bounds into a global physical trace bound.
The reference form is that of h, and the moving volume is that of g. -/
def nativePhysicalTraceContract (g h : SmoothRiemannianMetric II M) : Prop :=
  let α := canonicalFundamentalForm g
  let η := canonicalFundamentalForm h
  let μ := riemannianVolumeMeasure II M g
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler g → CanonicalKahler.Hermitian h → IsFiniteMeasure ν →
  ∀ k : ℕ, Module.finrank ℂ E = k + 1 → ∀ A : ℝ, 0 ≤ A →
    (∀ b : Module.Basis (Fin ((k + 1) * 2)) ℝ E, IsComplexOriented b →
      ∀ V : ℝ, nativeMassCeiling b (castForm (by omega) (formWedgePow η (k + 1))) V →
        nativeMassCeiling b (castForm (by omega)
          (DifferentialForm.wedge η (formWedgePow α k))) (A * V)) →
    let t := MixedTrace.complexTrace g η
    Integrable t μ ∧ (∫ x, t x ∂μ) ≤ ((k : ℝ) + 1) * A * ν.real univ ∧
      (∀ x, 0 ≤ t x) ∧ ∀ (L : C^∞⟮II, M; ℝ⟯) (C : ℝ),
        IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • η) →
        ∀ x, -(2 * C * t x) ≤ ΔG g (-L) x

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

private lemma exhaust_trace (μ : Measure M) (t : M → ℝ) (hp : ∀ x, 0 ≤ t x)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ f : C^∞⟮II, M; ℝ⟯, HasCompactSupport (⇑f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      Integrable (fun x => f x * t x) μ ∧ (∫ x, f x * t x ∂μ) ≤ B) :
    Integrable t μ ∧ (∫ x, t x ∂μ) ≤ B := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let K := CompactExhaustion.choice M
  choose χ hc hr ho using fun j =>
    CompactMixedLinearBound.exists_compact_cutoff (E := E) (K.isCompact j)
  let F := fun j x => χ j x * t x
  have hl : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (t x)) := by
    filter_upwards [] with x
    obtain ⟨n, hn⟩ := K.exists_mem x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with j hj
    dsimp only [F]
    rw [ho j (K.subset hj hn), one_mul]
  have hf := mass_limit μ F t (fun _ => B) (fun j =>
    ⟨(hb (χ j) (hc j) (hr j)).1, ae_of_all _ fun x => mul_nonneg (hr j x).1 (hp x),
      (hb (χ j) (hc j) (hr j)).2⟩) hl (by simp)
  exact ⟨hf.1, by simpa [ENNReal.toReal_ofReal hB] using hf.2.2⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma oriented_pair {k : ℕ} (hd : Module.finrank ℂ E = k + 1) :
    ∃ b : Module.Basis (Fin ((k + 1) * 2)) ℝ E, IsComplexOriented b ∧
      MixedTrace.IsComplexPairedBasis (b.reindex (finCongr (by omega :
        (k + 1) * 2 = 2 * (k + 1)))) := by
  let e : Module.Basis (Fin (k + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  refine ⟨complexRealBasis e, isComplexOriented_complexRealBasis e, ?_⟩
  intro i
  change (complexRealBasis e).reindex (finCongr (by omega)) ⟨2 * i.val + 1, by omega⟩ =
    Complex.I • (complexRealBasis e).reindex (finCongr (by omega)) ⟨2 * i.val, by omega⟩
  rw [PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 1
    (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
    PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 0
    (by change 2 * i.val = 0 + 2 * i.val; omega)]
  simp

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma hermitian_reference (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahler.Hermitian h) :
    IsSemipositive11 (canonicalFundamentalForm h) := by
  constructor
  · intro x v w
    simp only [canonicalFundamentalForm_apply h hh]
    exact hh x (J x v) w
  intro x v
  rw [canonicalFundamentalForm_apply h hh, hh]
  exact metric_inner_self_nonneg h x v

private lemma reference_mass {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (h : SmoothRiemannianMetric II M) (hh : CanonicalKahler.Hermitian h)
    (hv : IsFiniteMeasure (riemannianVolumeMeasure II M h))
    (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E)
    (hp : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr (by omega :
      (k + 1) * 2 = 2 * (k + 1))))) :
    nativeMassCeiling b (castForm (by omega)
      (formWedgePow (canonicalFundamentalForm h) (k + 1)))
      (((k + 1).factorial : ℝ) * (riemannianVolumeMeasure II M h).real univ) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  intro f hf hr
  let ν := riemannianVolumeMeasure II M h
  obtain ⟨hi, he⟩ := TerminalPhysicalVolume.integral_compact_support_volume hd
    (by omega) h hh b hp f hf
  rw [castForm_fun_smul] at he
  have hle : (∫ x, f x ∂ν) ≤ ν.real univ := by
    have hle := integral_mono hi (integrable_const (μ := ν) (1 : ℝ)) (fun x => (hr x).2)
    simpa [integral_const, smul_eq_mul] using hle
  rw [he, inv_mul_eq_div] at hle
  rw [mul_comm ((k + 1).factorial : ℝ)]
  exact (div_le_iff₀ (by positivity)).mp hle

private lemma compact_trace {k N : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (d : N = 2 * (k + 1)) (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahler.Hermitian g) (η : Form E M 2) (he : IsSemipositive11 η)
    (b : Module.Basis (Fin N) ℝ E) (hb : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr d)))
    (f : C^∞⟮II, M; ℝ⟯) (hf : HasCompactSupport (⇑f)) :
    let μ := riemannianVolumeMeasure II M g
    let t := MixedTrace.complexTrace g η
    Integrable (fun x => f x * t x) μ ∧
      (∫ x, f x * t x ∂μ) = (k.factorial : ℝ)⁻¹ * topIntegral b (f • castForm (by omega)
        (DifferentialForm.wedge η (formWedgePow (canonicalFundamentalForm g) k))) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  subst N
  have hb' : MixedTrace.IsComplexPairedBasis b := by simpa using hb
  exact NativePhysicalEnergyIntegral.integral_mul_complexTrace hd g η hg he.1 b hb' f hf

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scaled_trace {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (g : SmoothRiemannianMetric II M) (hg : CanonicalKahler.Hermitian g)
    (η : Form E M 2) (he : IsSemipositive11 η) (C : ℝ) (x : M) :
    MixedTrace.complexTrace g (C • η) x = C * MixedTrace.complexTrace g η x := by
  have hc : ∀ y v w, (C • η) y ![J y v, J y w] = (C • η) y ![v, w] := by
    intro y v w
    exact congrArg (C * ·) (he.1 y v w)
  obtain ⟨e, hj, h⟩ := MixedTrace.exists_normalizingFrame hd g hg x
  rw [MixedTrace.complexTrace_eq_normalizedSum g _ hc x e hj h,
    MixedTrace.complexTrace_eq_normalizedSum g _ he.1 x e hj h, Finset.mul_sum]
  rfl

omit [SigmaCompactSpace M] in
private lemma negative_cost {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (g : SmoothRiemannianMetric II M) (hg : CanonicalKahlerPotential.IsKahler g)
    (η : Form E M 2) (he : IsSemipositive11 η)
    (L : C^∞⟮II, M; ℝ⟯) (C : ℝ)
    (hl : IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • η)) (x : M) :
    -(2 * C * MixedTrace.complexTrace g η x) ≤ ΔG g (-L) x := by
  have hp := MixedTrace.complexTrace_nonneg hd g _ hg.1 hl.1 x (hl.2 x)
  rw [ComplexManifold.complexTrace_add, scaled_trace hd g hg.1 η he C] at hp
  have heq : DifferentialForm.exteriorDerivative (canonicalDC (-L)) =
      manifoldDdc J (-L) (-L).contMDiff := by
    unfold manifoldDdc
    rw [eq_manifoldDc_of_apply J (-L).contMDiff (canonicalDC_apply (-L))]
  have ht : laplacian (LeviCivita g) g (⇑(-L)) x = ΔG g (-L) x :=
    laplacian_levi_eq g (-L).contMDiff x
  rw [covariantLaplacian_canonicalDC g hg.1 hg.2 (-L) x, heq] at ht
  rw [← ht]
  linarith only [hp]

private lemma factorial_ratio (k : ℕ) (A v : ℝ) :
    (k.factorial : ℝ)⁻¹ * (A * (((k + 1).factorial : ℝ) * v)) = (k + 1 : ℝ) * A * v := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Pair the two physical normalizations before exhausting the regular set. -/
theorem native_physical_trace (g h : SmoothRiemannianMetric II M) :
    nativePhysicalTraceContract g h := by
  unfold nativePhysicalTraceContract
  intro α η μ ν hg hh hv k hd A ha hm t
  obtain ⟨b, hb, hp⟩ := oriented_pair hd
  have he : IsSemipositive11 η := hermitian_reference h hh
  have ht : ∀ x, 0 ≤ t x :=
    fun x => MixedTrace.complexTrace_nonneg hd g η hg.1 he.1 x (he.2 x)
  have hc := hm b hb _ (reference_mass hd h hh hv b hp)
  suffices h0 : Integrable t μ ∧ (∫ x, t x ∂μ) ≤ ((k : ℝ) + 1) * A * ν.real univ from
    ⟨h0.1, h0.2, ht, negative_cost hd g hg η he⟩
  apply exhaust_trace (E := E) μ t ht _ (by positivity)
  intro f hf hr
  obtain ⟨hi, heq⟩ := compact_trace hd (by omega) g hg.1 η he b hp f hf
  refine ⟨hi, heq.le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hc f hf hr) (by positivity)).trans
    (factorial_ratio k A (ν.real univ)).le

end DifferentialGeometry.PDE.RicciFlow
end
