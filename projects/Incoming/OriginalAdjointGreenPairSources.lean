/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointGreenPair
import OriginalAdjointSlicesSources

/-! # Divergence control on every interior slice of one actual adjoint -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- Test the specified density against every compact trial without selecting
a second adjoint. The cutoff approximation uses this same divergence. -/
def nativeGivenAdjointTestingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ioo a T, ∀ e ∈ Ioo s T, nativeForcingHeat S s e T P) →
    ∀ b c : ℝ, a < b → b < c → c < T →
    ∀ Z : ∀ x : M, TangentSpace II x,
    @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    let m := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
    ∀ W, nativeAdjointDynamics g ρ b c Z W → nativeExactPairRate g c (c - b) W →
    ∀ s ∈ Ioo b c, ∃ A : Vec, (∀ x, A x = W (c - s) x) ∧
      let F := rowAdjointDivergence (g s) (ρ s) A
      Integrable (fun x => F x ^ 2) (ν s) ∧
      2 * (c - s) * (∫ x, F x ^ 2 ∂ν s) ≤ m ∧
      (∃ h : ℕ → Sc, (∀ j, HasCompactSupport (h j)) ∧
        Tendsto (fun j => ∫ x, (F x - h j x) ^ 2 ∂ν s) atTop (𝓝 0)) ∧
      ∀ (h : Sc), HasCompactSupport h → ∀ (f : M →ᵇ ℝ), (∀ x, f x = h x) →
        ∀ v : Sc, (∀ x, v x = P s c f x) →
        let y := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) v x)
        Integrable y (μ c) ∧ Integrable (fun x => h x * F x) (ν s) ∧
          (∫ x, y x ∂μ c) = -(∫ x, h x * F x ∂ν s)

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma density_length (g : SmoothRiemannianMetric II M) (x : M)
    (w : TangentSpace II x) (k : ℝ) (hk : 0 < k)
    (hu : g.inner x (k⁻¹ • w) (k⁻¹ • w) ≤ 1) :
    g.inner x w w ≤ k ^ 2 := by
  have h := mul_le_of_le_one_right (sq_nonneg k) hu
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  rw [show k ^ 2 * (k⁻¹ * (k⁻¹ * g.inner x w w)) = g.inner x w w by field_simp] at h
  exact h

/-- Use the supplied W throughout, including transport for actual scalar heat
and approximation of the divergence at each proper time. -/
theorem native_given_adjoint_testing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeGivenAdjointTestingContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν hP b c hb hbc hc Z hz hu m W hw hr
  have htrial :=
    (native_fisher_commutation S hS a T B K₀ d ρ P hf hg hP b c hb hbc hc).2
  obtain ⟨hm, hgrad⟩ := native_terminal_gradient_bound S hS a T B K₀ d hg k ρ P hf he hν
    c ⟨hb.trans hbc, hc⟩ Z hz hu
  intro s hs
  have hst : s ∈ Ioo a T := ⟨hb.trans hs.1, hs.2.trans hc⟩
  have hp (x) := ((hf.2.1 s hst).2 x).1.1
  obtain ⟨A, hA, hgreen⟩ :=
    native_adjoint_green_pair g ρ b c Z W hw s hs hp (k s) (he s hst)
  refine ⟨A, hA, ?_⟩
  intro F
  have hpair (h : Sc) (hh : HasCompactSupport h) (f : M →ᵇ ℝ) (heq : ∀ x, f x = h x)
      (v : Sc) (hv : ∀ x, v x = P s c f x) :
      let y := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) v x)
      Integrable y (μ c) ∧ Integrable (fun x => h x * F x) (ν s) ∧
        (∫ x, y x ∂μ c) = -(∫ x, h x * F x ∂ν s) := by
    obtain ⟨u, _, _, hmatch, htr⟩ := htrial s hs f h hh heq
    have hvc : v = u c := ContMDiffMap.ext fun x =>
      (hv x).trans (hmatch c ⟨hs.2, le_rfl⟩ x).symm
    subst v
    obtain ⟨K, V, N, M₀, hK, hV, hN, hM, U, ho, hj, hU, hmU, hd, hrho, hbnd, hcurv, hvol,
      hL, hlap, hval, hgu, hact⟩ := htr
    have hsub : Ioc s c ⊆ Ioo a T := fun _ h => ⟨hst.1.trans h.1, h.2.trans_lt hc⟩
    have hsub' : Ioo s c ⊆ Ioo b c := fun _ h => ⟨hs.1.trans h.1, h.2⟩
    have hpos t (ht : t ∈ Ioc s c) x := ((hf.2.1 t (hsub ht)).2 x).1.1
    have hlen (t) (ht : t ∈ Ioo s c) := (hw.2.2.2 t (hsub' ht)).1
    obtain ⟨hy, _, heq'⟩ := native_compact_transport S hS c (c - b) W hw.1 hr
      s K V N M₀ (by simpa only [sub_sub_cancel] using hs.1) hs.2 (hg.1 hst) hK hV hN hM
      (U ∩ Ioo a T) (ho.inter isOpen_Ioo) (inter_subset_left.trans hj) (subset_inter hU hsub)
      h ρ u Z hh (hf.1.mono (prod_mono inter_subset_right Subset.rfl))
      (hmU.mono (prod_mono inter_subset_left Subset.rfl)) (fun t ht => hd t ht.1)
      (fun t ht => ⟨hpos t ht, hrho t ht⟩) hlen hz hu hw.2.2.1 hcurv hvol
      (fun t ht x => (density_length (g t) x _ _ (hpos t (Ioo_subset_Ioc_self ht) x)
        (hlen t ht x)).trans (hbnd t ht x)) hL hlap hval hgu hact
    obtain ⟨hl, hpr⟩ := hgreen h hh
    exact ⟨hy, hl, heq'.trans hpr⟩
  have : IsProbabilityMeasure (ν s) := hν.1 s ⟨hst.1.le, hst.2⟩
  refine And.imp_right (fun h => ⟨h.1, h.2, hpair⟩)
    (native_divergence_testing S a T B K₀ d ρ hf s c m hst.1 hs.2 hc hm.1 (ν s)
      inferInstance A ?_)
  intro h hh
  obtain ⟨L, hL⟩ := (hh : IsCompact (tsupport h)).exists_bound_of_continuousOn
    h.contMDiff.continuous.continuousOn
  have hl (x) : ‖h x‖ ≤ max L 0 := by
    by_cases hx : x ∈ tsupport h
    · exact (hL x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _
  let f := BoundedContinuousFunction.ofNormedAddCommGroup h h.contMDiff.continuous (max L 0) hl
  obtain ⟨e, hce, het⟩ := exists_between hc
  have hpe := hP s hst e ⟨hs.2.trans hce, het⟩
  obtain ⟨u, hheat, hcont, h0, hmatch, hbound⟩ :=
    hpe s ⟨le_rfl, hs.2.trans hce⟩ f h (fun _ => rfl)
  have hp' := (hpair h hh f (fun _ => rfl) (u c) (hmatch c ⟨hs.2, hce.le⟩)).2.2
  have hg' := (hgrad s e hst.1 hs.2 hce het hpe f u hheat hcont h0 hbound).2
  rw [hp', neg_sq] at hg'
  exact hg'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_given_adjoint_testing))

end DifferentialGeometry.PDE.RicciFlow
end
