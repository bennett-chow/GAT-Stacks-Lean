/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofGenericForms

/-! Whole-proof SOURCE, uncompiled. Weak graph and variational equations are recovered
from the actual real minimal Hodge form on the same domain and the produced normalization. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
/-- Scalar real-part calculation, shared before inserting the physical energy values. -/
theorem scalar_hermitian_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]

universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance formRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance formRealPhysicalInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] :
    InnerProductSpace ℝ (QL2 g) := InnerProductSpace.rclikeToReal ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)

/-- Skew energy is derived for the given H from the actual integrated invariance and H²=-1. -/
theorem action_energy_skew (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
    (u v : graphDomain B) : energy B (H u) v = -energy B u (H v) := by
  exact bilinear_energy_skew (energy B)
    H.toContinuousLinearEquiv.toContinuousLinearMap hD.2.2.1 hD.2.2.2.2.1 u v

/-- The real part of the inherited Hermitian energy is the original physical energy. -/
theorem domain_complexEnergy_re (u v : graphDomain B) :
    (CanonicalMinimalHodgeJOriginal.complexEnergy B H u v).re = energy B u v := by
  exact scalar_hermitian_re (energy B u v) (energy B (H u) v)

variable [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (F : PhysicalMap g) [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g)
  (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
  (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
  (hN : NormalizationLaws g hg F B H K P T V)

/-- Exact real part of the physical normalized mass pairing. -/
theorem normalized_physical_inner_re (x y : CovectorL2 g) :
    (⟪T x, T y⟫_ℂ).re = ⟪x, y⟫_ℝ := normalized_inner_re T x y

include hN
/-- Exact full physical mass pairing, retaining the canonical J sign. -/
theorem normalized_physical_inner (x y : CovectorL2 g) :
    ⟪T x, T y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) + Complex.I *
      (⟪CanonicalMinimalHodgeJOriginal.J0 g hg x, y⟫_ℝ : ℂ) :=
  normalized_inner T
    (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
    hN.2.2.1 x y

/-- The actual complex weak graph is equivalent to the same real weak graph.
The imaginary part is derived using integrated J invariance, not assumed separately. -/
theorem complexWeakGraph_iff (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
    (x h : CovectorL2 g) : ComplexWeakGraph g B P (T x) (T h) ↔
      ∃ u : graphDomain B, realize B u = x ∧ ∀ v, energy B u v = ⟪h, realize B v⟫_ℝ := by
  exact heat_form_app% generic_complexWeakGraph_iff [
    (CovectorL2 g), (QL2 g), ↥(graphDomain B), ↥(complexGraphDomain B),
    (inferInstance : NormedAddCommGroup (CovectorL2 g)),
    (inferInstance : InnerProductSpace ℝ (CovectorL2 g)), qN, qI,
    (inferInstance : NormedAddCommGroup (graphDomain B)),
    (inferInstance : NormedSpace ℝ (graphDomain B)),
    (inferInstance : NormedAddCommGroup (complexGraphDomain B)),
    (inferInstance : NormedSpace ℝ (complexGraphDomain B)),
    T, V, (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap,
    H.toContinuousLinearEquiv.toContinuousLinearMap, (realize B),
    (fun w : complexGraphDomain B => P w), (fun u v : graphDomain B => energy B u v),
    (complexGraphEnergy B), hN.2.2.1, hN.2.2.2.2.1, hN.2.2.2.2.2, hD.2.1,
    (action_energy_skew g hg B C H hD),
    (CanonicalMinimalHodgeJProof.l2J_inner_skew g hg), x, h]

/-- The normalized complex variational equation comes from two real equations,
at f and Jf, for the same supplied real variational solution. -/
theorem complex_variational (W : Minimal.Realization.FormResolvents B)
    (hW : Minimal.Realization.VariationalResolvent B W)
    (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
    (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) (w : complexGraphDomain B) :
    complexGraphEnergy B (V (W r f)) w +
      (r.val : ℂ) * ⟪T (Minimal.Realization.resolvent B W r f), P w⟫_ℂ =
        ⟪T f, P w⟫_ℂ := by
  have he := heat_form_app% generic_variational_iff [
    (CovectorL2 g), (QL2 g), ↥(graphDomain B), ↥(complexGraphDomain B),
    (inferInstance : NormedAddCommGroup (CovectorL2 g)),
    (inferInstance : InnerProductSpace ℝ (CovectorL2 g)), qN, qI,
    (inferInstance : NormedAddCommGroup (graphDomain B)),
    (inferInstance : NormedSpace ℝ (graphDomain B)),
    (inferInstance : NormedAddCommGroup (complexGraphDomain B)),
    (inferInstance : NormedSpace ℝ (complexGraphDomain B)),
    T, V, (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap,
    H.toContinuousLinearEquiv.toContinuousLinearMap, (realize B),
    (fun w : complexGraphDomain B => P w), (fun u v : graphDomain B => energy B u v),
    (complexGraphEnergy B), hN.2.2.1, hN.2.2.2.2.1, hN.2.2.2.2.2, hD.2.1,
    (action_energy_skew g hg B C H hD),
    (CanonicalMinimalHodgeJProof.l2J_inner_skew g hg), r.val, f, (W r f)]
  exact he.mpr (fun v => hW.2.1 r f v) w

/-- Full complex uniqueness follows from the real-part equation on the actual form domain. -/
theorem complex_variational_unique (W : Minimal.Realization.FormResolvents B)
    (hW : Minimal.Realization.VariationalResolvent B W)
    (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) (w : complexGraphDomain B)
    (hw : ∀ v, complexGraphEnergy B w v + (r.val : ℂ) * ⟪P w, P v⟫_ℂ = ⟪T f, P v⟫_ℂ) :
    w = V (W r f) := by
  obtain ⟨u, rfl⟩ := V.surjective w
  apply congrArg V
  apply hW.2.2 r f u
  have he : ∀ a b, (complexGraphEnergy B (V a) (V b)).re = energy B a b := by
    intro a b
    exact (congrArg Complex.re (hN.2.2.2.2.2 a b)).trans
      (domain_complexEnergy_re g B H a b)
  exact heat_form_app% generic_variational_real [
    (CovectorL2 g), (QL2 g), ↥(graphDomain B), ↥(complexGraphDomain B),
    (inferInstance : NormedAddCommGroup (CovectorL2 g)),
    (inferInstance : InnerProductSpace ℝ (CovectorL2 g)), qN, qI,
    (inferInstance : NormedAddCommGroup (graphDomain B)),
    (inferInstance : NormedSpace ℝ (graphDomain B)),
    (inferInstance : NormedAddCommGroup (complexGraphDomain B)),
    (inferInstance : NormedSpace ℝ (complexGraphDomain B)),
    T, V, (realize B), (fun w : complexGraphDomain B => P w),
    (fun a b : graphDomain B => energy B a b), (complexGraphEnergy B),
    hN.2.2.2.2.1, he, r.val, f, u, hw]

end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
