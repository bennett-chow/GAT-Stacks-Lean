/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDualContraction
import OriginalRotationTestSources

/-! # Propagation of the rotated gradient error -/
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

/-- Compare any two proper clocks after both paths have started.
The final bound has no dependence on their individual sup norms. -/
def nativeTransverseContractionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ ρ, nativeFisherFamily S a T B K₀ d ρ →
    ∀ r s b t c : ℝ, a < r → r < b → a < s → s < b → b < t → t < c → c < T →
    ∀ u v, nativeInteriorHeat S r T u → nativeInteriorHeat S s T v →
    (∃ N : ℝ, 0 ≤ N ∧ ∀ w ∈ Ioo r T, ∀ x, |u w x| ≤ N) →
    (∃ N : ℝ, 0 ≤ N ∧ ∀ w ∈ Ioo s T, ∀ x, |v w x| ≤ N) →
    ∀ L H : ℝ, 0 ≤ L → 0 ≤ H →
    (∀ w ∈ Ioc b c, ∀ x, normGradSqFun (g w) (u w) x ≤ L ^ 2) →
    (∀ w ∈ Ioc b c, ∀ x, normGradSqFun (g w) (v w) x ≤ H ^ 2) →
    let V := fun w x => gradFun (g w) (v w) x -
      ComplexManifold.canonicalRealTangentJ x (gradFun (g w) (u w) x)
    let err := fun w x => ρ w x * (g w).inner x (V w x) (V w x)
    Integrable (err t) (μ t) →
      Integrable (err c) (μ c) ∧ (∫ x, err c x ∂μ c) ≤ ∫ x, err t x ∂μ t

open private rotated_pair from OriginalRotationTestSources
open private density_length from OriginalAdjointGreenPairSources
open DifferentialGeometry.Tensor0SBundle
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric II M

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma diff_bound (g : Met) (x : M) (p q : TangentSpace II x)
    (A B : ℝ) (ha : g.inner x p p ≤ A) (hb : g.inner x q q ≤ B) :
    g.inner x (p - q) (p - q) ≤ 2 * (A + B) := by
  have h := metric_inner_self_nonneg g x (p + q)
  simp only [map_add, add_apply, map_sub, sub_apply] at h ⊢
  linarith only [h, ha, hb]

private lemma adjoint_mass_le (g : ℝ → Met) (ρ : ℝ → Sc) {b c : ℝ}
    (hp : ∀ t ∈ Ioo b c, ∀ x, 0 < ρ t x)
    {Z : ∀ x : M, TangentSpace II x} {W : ℝ → ∀ x : M, TangentSpace II x}
    (hw : nativeAdjointDynamics g ρ b c Z W) (t : ℝ) (ht : t ∈ Ioo b c) :
    let μ := fun v => riemannianVolumeMeasure II M (g v)
    let X := fun s x => (ρ s x)⁻¹ • W (c - s) x
    (∫ x, ρ t x * (g t).inner x (X t x) (X t x) ∂μ t) ≤
      ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c := by
  intro μ X
  let A := fun s => ∫ x, ρ s x * ambientGradientSquare (g s) (X s) x ∂μ s
  have hn : 0 ≤ ∫ s in t..c, A s := by
    rw [intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_nonneg measurableSet_Ioo
    intro s hs
    exact integral_nonneg fun x =>
      mul_nonneg (hp s ⟨ht.1.trans hs.1, hs.2⟩ x).le (MetricFiberData.inner_nonneg _ _)
  exact (le_add_of_nonneg_right (mul_nonneg zero_le_two hn)).trans (hw.2.2.2 t ht).2.2.2.1

/-- Both caloric paths test the same adjoint. Subtract before applying
the mass estimate, so the result is a contraction of the difference. -/
theorem native_transverse_contraction {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseContractionContract S := by
  intro hS a T B K₀ d hg g μ ρ hf r s b t c ha hb hs hsb ht htc hc u v hu hv hN hM
    L H hL hH hq hq' V err hi
  have hab := ha.trans hb
  have hbc := ht.trans htc
  have ht' : t ∈ Ioo b c := ⟨ht, htc⟩
  have hp (w) (h : w ∈ Ioc b c) := hf.2.1 w ⟨hab.trans h.1, h.2.trans_lt hc⟩
  have hρ (w) (h : w ∈ Ioc b c) (x) := ((hp w h).2 x).1.1
  have hd : c ∈ Ioc b c := ⟨hbc, le_rfl⟩
  have hJ := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
  let R := fun w x => ComplexManifold.canonicalRealTangentJ x (gradFun (g w) (u w) x)
  let A : ℝ → Vec := fun w => ⟨V w, (gradG (g w) (v w)).contMDiff.sub_section
    (hJ.clm_bundle_apply (gradG (g w) (u w)).contMDiff)⟩
  have hE : 0 ≤ ∫ x, err t x ∂μ t := integral_nonneg fun x =>
    mul_nonneg (hρ t (Ioo_subset_Ioc_self ht') x).le (metric_inner_self_nonneg _ _ _)
  refine native_dual_contraction (g c) (ρ c) (hρ c hd) (hp c hd).1 (A c)
    (2 * (H ^ 2 + L ^ 2)) _ hE ?_ ?_
  · obtain ⟨e, hce, he⟩ := exists_between hc
    have hk := (hg.2 b e hab (hbc.trans hce) he).1.1 c ⟨hbc, hce⟩
    exact fun x => diff_bound (g c) x (gradFun (g c) (v c) x) (R c x) _ _
      (hq' c hd x) ((hk.1 x _ _).le.trans (hq c hd x))
  intro Z hz
  have hm := Z.contMDiff.continuous.measurable
  have hn := ae_of_all (μ c) hz
  obtain ⟨W, hw, hr, _⟩ := native_fisher_adjoint_slices S hS a T B K₀ d ρ hg.1 hf
    b c hab hbc hc Z hm hn
  let X := fun w x => (ρ w x)⁻¹ • W (c - w) x
  have hX (w) (h : w ∈ Ioo b c) (x) := (hw.2.2.2 w h).1 x
  have hx (w) (h : w ∈ Ioo b c) (x) := density_length (g w) x (W (c - w) x)
    (ρ w x) (hρ w (Ioo_subset_Ioc_self h) x) (hX w h x)
  obtain ⟨hip, hif, hpf⟩ := native_interior_transport S hS a T B K₀ d hg ρ hf s b c hs hsb
    hbc hc v hv hM H hH hq' W Z hw.1 hr hw.2.2.1
    (fun w h x => ⟨hX w h x, hx w h x⟩) hm hn t ht'
  obtain ⟨hir, hio, hro⟩ := rotated_pair S hS hg hf ha hb hbc hc hu hN L hL hq hw hr hm hn t ht'
  have hlag : c - t ∈ Ioo (0 : ℝ) (c - b) := ⟨sub_pos.mpr htc, sub_lt_sub_left ht c⟩
  have hy : ContMDiff II (ModelWithCorners.prod II II) ∞
      (fun x : M => (⟨x, W (c - t) x⟩ : TangentBundle II M)) :=
    contMDiffOn_univ.mp (hw.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hlag, mem_univ x⟩))
  have hpt := hρ t (Ioo_subset_Ioc_self ht')
  have hsm := ((ρ t).contMDiff.inv₀ fun x => (hpt x).ne').smul_section hy
  have hpair := (native_terminal_pair_bound (g t) (ρ t) hpt
    (hp t (Ioo_subset_Ioc_self ht')).1 (X t) hsm.continuous.measurable
    (ae_of_all _ (hX t ht'))).2.2 (A t) hi
  have hle := adjoint_mass_le g ρ (fun w h => hρ w (Ioo_subset_Ioc_self h)) hw t ht'
  have heq : (∫ x, ρ c x * (g c).inner x (A c x) (Z x) ∂μ c) =
      ∫ x, ρ t x * (g t).inner x (X t x) (A t x) ∂μ t := by
    have e1 : (fun x => ρ c x * (g c).inner x (A c x) (Z x)) =
        fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (v c) x) -
          ρ c x * (g c).inner x (R c x) (Z x) := by
      funext x
      change ρ c x * (g c).inner x (gradFun (g c) (v c) x - R c x) (Z x) = _
      rw [map_sub, sub_apply, mul_sub, (g c).symm x _ (Z x)]
    let dv : M → ℝ := fun x => mfderiv II 𝓘(ℝ) (v t) x (W (c - t) x)
    have e2 : (fun x => ρ t x * (g t).inner x (X t x) (A t x)) =
        fun x => dv x -
          ρ t x * (g t).inner x (R t x) (X t x) := by
      funext x
      change ρ t x * (g t).inner x (X t x) (gradFun (g t) (v t) x - R t x) = _
      rw [map_sub, mul_sub, (g t).symm x (X t x) (R t x)]
      unfold X dv
      rw [map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hpt x).ne',
        inner_gradFun_right]
    rw [e1, e2, integral_sub hif hio, integral_sub (show Integrable dv (μ t) from hip) hir]
    exact congrArg₂ (· - ·) hpf.symm hro.symm
  rw [heq]
  exact hpair.2.trans (mul_le_mul_of_nonneg_right hle hE)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_contraction))

end DifferentialGeometry.PDE.RicciFlow
end
