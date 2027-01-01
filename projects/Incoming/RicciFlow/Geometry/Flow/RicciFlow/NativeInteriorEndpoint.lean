/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationTrace

/-! # From interior constancy to the terminal scalar pairing -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- An earlier scalar path is already smooth on a neighborhood of the
terminal clock. Only the density field needs a weak endpoint trace. -/
def nativeInteriorEndpointContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ b c : ℝ, b < c →
  ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → Ioc b c ⊆ U →
  ∀ (ρ u : ℝ → Sc) (W : ℝ → ∀ x : M, TangentSpace I x) (Z : ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ) →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ) →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M))
      (Ioo (0 : ℝ) (c - b) ×ˢ univ) →
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let X := fun t x => (ρ t x)⁻¹ • W (c - t) x
  let P := fun t x => mfderiv I 𝓘(ℝ) (u t) x (W (c - t) x)
  let F := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
  (∀ t ∈ Ioc b c, (∀ x, 0 < ρ t x) ∧ (∫ x, ρ t x ∂μ t) = 1) →
  ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Ioc b c, ∀ x, normGradSqFun (g t) (u t) x ≤ C ^ 2) →
  (∀ t ∈ Ioo b c, ∀ x, (g t).inner x (X t x) (X t x) ≤ 1) →
  @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
    (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
  (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
  nativeLocalCovectorTrace g ρ c X Z →
  (∀ s t : ℝ, b < s → s < t → t < c → Integrable (P s) (μ s) ∧
    (∫ x, P s x ∂μ s) = ∫ x, P t x ∂μ t) →
  ∀ s ∈ Ioo b c, Integrable (P s) (μ s) ∧ Integrable F (μ c) ∧
    (∫ x, P s x ∂μ s) = ∫ x, F x ∂μ c

/-- The terminal test is taken to the right of the specified interior
clock. The physical constant is already its value at that clock. -/
theorem native_interior_endpoint {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeInteriorEndpointContract S := by
  intro hS b c _ U ho hj hU ρ u W Z hf hu hw g μ X P F hp C hc hq hx hz hn htr he s hs
  have hi : Icc s c ⊆ Ioc b c := fun _ h => ⟨hs.1.trans_le h.1, h.2⟩
  obtain ⟨r, hr⟩ := exists_between hs.2
  have hF : Integrable F (μ c) ∧ (∫ x, F x ∂μ c) = ∫ x, P s x ∂μ s := by
    refine native_terminal_test S hS s c C _ U hs.2 hc ho hj (hi.trans hU)
      ρ u X Z hf hu (fun t ht => hp t (hi ht)) (fun t ht => hq t (hi ht)) ?_ hz hn htr ?_
    · intro t ht
      have ht' : t ∈ Ioo b c := ⟨hs.1.trans ht.1, ht.2⟩
      have hlag : c - t ∈ Ioo (0 : ℝ) (c - b) :=
        ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht'.1 c⟩
      have hy : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => (⟨x, W (c - t) x⟩ : TangentBundle I M)) :=
        contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun y _ => ⟨hlag, mem_univ y⟩))
      have hρ := (ρ t).contMDiff.inv₀ (fun x => ((hp t (Ioo_subset_Ioc_self ht')).1 x).ne')
      exact ⟨(hρ.smul_section hy).continuous.measurable, hx t ht'⟩
    · intro t ht
      refine Eq.trans ?_ (he s t hs.1 ht.1 ht.2).2.symm
      apply integral_congr_ae
      filter_upwards with x
      change ρ t x * (g t).inner x ((ρ t x)⁻¹ • W (c - t) x) (gradFun (g t) (u t) x) = P t x
      rw [map_smul, smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ ((hp t (hi (Ioo_subset_Icc_self ht))).1 x).ne']
      exact inner_gradFun_right (g t) (u t) x (W (c - t) x)
  exact ⟨(he s r hs.1 hr.1 hr.2).1, hF.1, hF.2.symm⟩

end DifferentialGeometry.PDE.RicciFlow
end
