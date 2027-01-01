/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors
import OriginalDiscResolutionCoverSources

/-! # The adapted patch from an ambient chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

variable [T2Space M]

/-- Produce the original adapted patch, with no supplied local
field and no metric or form identifications on the punctured part. -/
def nativeDiscGeometricPatchContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) (Θ : Form E M 2), IsSemipositive11 Θ →
  ∀ (L : C^∞⟮II, Ω; ℝ⟯) (n : ℕ) (V : Set Ω) (r : ℝ), 0 < r →
    let U : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
    ∀ (ψ : Model (n + 2) → M) (s : Finset (Fin (n + 2))) (q : Model (n + 2) → ℝ),
      ContMDiffOn 𝓘(ℝ, Model (n + 2)) II ∞ ψ U →
      (∀ x ∈ (U : Set (Model (n + 2))),
        MDifferentiableAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ψ x ∧
          Function.Injective (mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x)) →
      ContDiffOn ℝ ∞ q U → (∀ x ∈ (U : Set (Model (n + 2))), 0 < q x) →
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * r), coordinate n x = 0 →
        (RankMass.complexGram
          (tangentBilinear (swappedField (nativeDiscChartField Θ ψ) i x))).rank ≤ n) →
      (∀ x ∈ (U : Set (Model (n + 2))), (∀ i ∈ s, coord n i x ≠ 0) →
        ∃ hx : ψ x ∈ Ω, L ⟨ψ x, hx⟩ = 1 - Real.log (q x * ∏ i ∈ s, ‖coord n i x‖ ^ 2)) →
      (∀ p ∈ V, ∃ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
        (∀ i ∈ s, coord n i x ≠ 0) ∧ ψ x = (p : M)) →
      nativeDiscAdaptedPatch L (h.restrictOpen Ω)
        (pullback (Subtype.val : Ω → M) contMDiff_subtype_val Θ) n V

open private chart_field_apply from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors

private lemma reg_witness (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Metric.ball (0 : Model (n + 2)) (2 * r), ∀ i, coord n i x ≠ 0 := by
  let v : Model (n + 2) := WithLp.toLp 2 (fun _ => (1 : ℂ))
  let t : ℝ := r / (1 + ‖v‖)
  have ht : 0 < t := by dsimp only [t]; positivity
  refine ⟨(t : ℂ) • v, Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h : t * (1 + ‖v‖) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith
  intro i
  rw [map_smul, show coord n i v = (1 : ℂ) from rfl, smul_eq_mul, mul_one]
  exact_mod_cast ht.ne'

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma lift_chart {d : ℕ} (Ω : TopologicalSpace.Opens M) (ψ : Model d → M)
    (R : M → Ω) (hR : ∀ z ∈ Ω, (R z : M) = z) (x : Model d) (hx : ψ x ∈ Ω)
    (hψ : MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) ψ x) :
    MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) (R ∘ ψ) x ∧
      (Subtype.val : Ω → M) ∘ (R ∘ ψ) =ᶠ[𝓝 x] ψ := by
  have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ R (ψ x) := by
    apply (ContMDiffAt.subtypeVal_comp_iff Ω R (ψ x)).mp
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Ω.isOpen.mem_nhds hx] with z hz
    exact hR z hz
  refine ⟨(h.mdifferentiableAt (by simp)).comp x hψ, ?_⟩
  filter_upwards [hψ.continuousAt.eventually (Ω.isOpen.mem_nhds hx)] with y hy
  exact hR _ hy

omit [FiniteDimensional ℂ E] [T2Space M] in
private lemma field_germ {d : ℕ} (Ω : TopologicalSpace.Opens M) (α : Form E M 2)
    (ψ : Model d → M) (f : Model d → Ω) (x : Model d)
    (hf : MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) f x)
    (he : (Subtype.val : Ω → M) ∘ f =ᶠ[𝓝 x] ψ) (v w : Model d) :
    let e := mfderiv 𝓘(ℝ, Model d) II ψ x
    let e' := mfderiv 𝓘(ℝ, Model d) II f x
    α (ψ x) ![e v, J (ψ x) (e w)] =
      pullback (Subtype.val : Ω → M) contMDiff_subtype_val α (f x) ![e' v, J (f x) (e' w)] := by
  intro e e'
  let j := (Subtype.val : Ω → M)
  let a := j ∘ f
  have hi : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) j (f x) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)).mdifferentiableAt (by simp)
  let b := mfderiv II II j (f x)
  let c := mfderiv 𝓘(ℝ, Model d) II a x
  have ha : c = b.comp e' := mfderiv_comp x (ComplexManifold.mdifferentiableAt_real_of_complex hi)
    (ComplexManifold.mdifferentiableAt_real_of_complex hf)
  have hv : b ∘ ![e' v, J (f x) (e' w)] = ![c v, J (a x) (c w)] := by
    rw [ha]
    funext i
    fin_cases i
    · rfl
    exact canonicalRealTangentJ_mfderiv hi (e' w)
  let eval : M → E → E → ℝ := fun z p q => α z ![p, J z q]
  have hc (u : Model d) : (c u : E) = (e u : E) := by
    have h := he.mfderiv_eq (I := 𝓘(ℝ, Model d)) (I' := II)
    exact congrArg (fun T : TangentSpace 𝓘(ℝ, Model d) x →L[ℝ] TangentSpace II (a x) =>
      (T u : E)) h
  rw [pullback_apply, compContinuousLinearMap_apply]
  refine Eq.trans ?_ (congrArg (fun l => α (a x) l) hv.symm)
  change eval (ψ x) (e v) (e w) = eval (a x) (c v) (c w)
  rw [hc v, hc w, show a x = ψ x from he.self_of_nhds]

/-- Use the full-ball tensors and a lift taking values in the
original open manifold wherever all the active coordinates are nonzero. -/
theorem native_disc_geometric_patch (h : SmoothRiemannianMetric II M) :
    nativeDiscGeometricPatchContract h := by
  classical
  intro hh Ω Θ ht L n V r hr U ψ s q hs hd hq hp hRank hlog hcov
  obtain ⟨hF, g, hg, hb⟩ := native_disc_chart_tensors h hh Θ ht (n + 1) U ψ hs hd
  obtain ⟨y, hy, hy'⟩ := reg_witness n r hr
  obtain ⟨he, _⟩ := hlog y hy (fun i _ => hy' i)
  let p₀ : Ω := ⟨ψ y, he⟩
  let R : M → Ω := fun z => if hz : z ∈ Ω then ⟨z, hz⟩ else p₀
  have eqR (z) (hz : z ∈ Ω) : (R z : M) = z := by simp [R, hz]
  let f := R ∘ ψ
  refine ⟨r, hr, g, nativeDiscChartField Θ ψ, s, q, f, hg, hF, hq, hp, hRank, ?_, ?_⟩
  · intro x hx hi e
    obtain ⟨hm, hl⟩ := hlog x hx hi
    obtain ⟨hfx, ha⟩ := lift_chart Ω ψ R eqR x hm (hd x hx).1
    refine ⟨hfx, ?_, ?_, ?_⟩
    · intro v w
      have ht' := field_germ Ω (canonicalFundamentalForm h) ψ f x hfx ha v w
      have hh' := HolomorphicPullbackHarmonic.hermitian_restrictOpen h hh.1 Ω
      dsimp only at ht'
      rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
        canonicalFundamentalForm_apply h hh.1, hh.1,
        canonicalFundamentalForm_apply _ hh', hh'] at ht'
      exact (hb x hx v w).trans ht'
    · intro v w
      exact (chart_field_apply Θ ψ x v w).trans (field_germ Ω Θ ψ f x hfx ha v w)
    exact (congrArg (⇑L) (show f x = ⟨ψ x, hm⟩ from Subtype.ext (eqR _ hm))).trans hl
  intro p hV
  obtain ⟨x, hx, hi, hx'⟩ := hcov p hV
  refine ⟨x, hx, hi, Subtype.ext ?_⟩
  exact (eqR _ (hx'.symm ▸ p.property)).trans hx'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_geometric_patch))

end DifferentialGeometry.PDE.RicciFlow
end
