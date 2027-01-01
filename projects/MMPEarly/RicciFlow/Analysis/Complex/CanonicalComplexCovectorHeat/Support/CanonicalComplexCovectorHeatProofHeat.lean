/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofForms
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofOperator
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofHeatMaps
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofStrong

/-! Whole-proof SOURCE, uncompiled. Weak graph and variational equations are recovered
from the actual real minimal Hodge form on the same domain and the produced normalization. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
/-- Replacing equal scalar energies and norms preserves the complete interval identity. -/
theorem interval_energy_replace (a b c d s : ℝ) (e f : ℝ → ℝ)
    (he : e = f) (ha : a = c) (hb : b = d)
    (h : IntervalIntegrable f volume 0 s ∧ c ^ 2 + 2 * (∫ t in 0..s, f t) = d ^ 2) :
    IntervalIntegrable e volume 0 s ∧ a ^ 2 + 2 * (∫ t in 0..s, e t) = b ^ 2 := by
  rw [he, ha, hb]
  exact h

universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance heatRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance heatRealPhysicalInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] :
    InnerProductSpace ℝ (QL2 g) := InnerProductSpace.rclikeToReal ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)

variable [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (F : PhysicalMap g) [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g)
  (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
  (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
  (hN : NormalizationLaws g hg F B H K P T V)


variable [qComplete : CompleteSpace (QL2 g)]

variable (W : Minimal.Realization.FormResolvents B)
  (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
  (S : BoundedC0Semigroup (CovectorL2 g))
  (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
  (hHeat : Minimal.Realization.HeatContract B W A S U)
  (Ac : QL2 g →ₗ.[ℂ] QL2 g)
  (hgA : ∀ x h, (T x, T h) ∈ Ac.graph ↔ (x, h) ∈ A.graph)
  (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
  (hRc : ∀ r f, Rc r (T f) = T (Minimal.Realization.resolvent B W r f))
  (Sc : ℝ → QL2 g →L[ℂ] QL2 g)
  (hSc : ∀ t f, 0 ≤ t → Sc t (T f) = T (S t f))
  (Uc : ℝ → QL2 g →L[ℂ] complexGraphDomain B)
  (hUc : ∀ t f, 0 < t → Uc t (T f) = V (U t f))

omit gI [CompleteSpace (QL2 g)] in
include hRc in
/-- The literal Euler step is exactly the same normalized real backward step. -/
theorem heat_euler_step (t : Minimal.Realization.PositiveShift) (n : ℕ) (f : CovectorL2 g) :
    complexEuler g Rc t n (T f) = T (Minimal.Realization.eulerStep B W t n f) := by
  dsimp only [complexEuler, Minimal.Realization.eulerStep]
  rw [smul_apply, hRc, smul_apply, map_smul]
  exact Complex.coe_smul _ _

omit gI [CompleteSpace (QL2 g)] in
include hRc hSc hHeat in
/-- The entire n+1 Euler sequence converges to the actual complex heat. -/
theorem heat_euler_limit (t : Minimal.Realization.PositiveShift) (x : QL2 g) :
    Tendsto (fun n => ((complexEuler g Rc t n) ^ (n + 1)) x) atTop (𝓝 (Sc t.val x)) := by
  obtain ⟨f, rfl⟩ := T.surjective x
  rw [hSc t.val f (le_of_lt t.property)]
  apply entire_sequence_transport T _ _ _ _ (hHeat.1 t f)
  intro n
  exact transported_powers T (Minimal.Realization.eulerStep B W t n)
    (complexEuler g Rc t n)
    (heat_euler_step (g := g) (B := B) (W := W) (T := T) (Rc := Rc) hRc t n) (n + 1) f

omit gI [CompleteSpace (QL2 g)] in
include hgA hSc hHeat in
/-- The positive operator is the exact right generator on its entire graph. -/
theorem heat_right_generator (x h : QL2 g) :
    HasDerivWithinAt (fun t : ℝ => Sc t x) (-h) (Ici 0) 0 ↔ (x, h) ∈ Ac.graph := by
  obtain ⟨f, rfl⟩ := T.surjective x
  obtain ⟨k, rfl⟩ := T.surjective h
  exact (right_derivative_transport T (fun t => S t f) (fun t => Sc t (T f)) k
    (fun t ht => hSc t f ht)).trans ((hHeat.2.2.2.2.1 f k).trans (hgA f k).symm)

omit gI [CompleteSpace (QL2 g)] in
include hgA hSc hHeat in
/-- Positive-time strong solutions retain the actual initial trace and operator domain. -/
theorem heat_strong_solution (x : QL2 g) : IsComplexHeatSolution g Ac x (fun t => Sc t x) := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have hr := hHeat.2.2.2.2.2.2.2.2.2.2.2.1 f
  have ht := strong_condition_transport T A Ac hgA f (fun t => S t f) hr
  exact strong_condition_congr Ac (T f) (fun t => T (S t f)) (fun t => Sc t (T f))
    (fun t ht => hSc t f ht) ht

omit gI [CompleteSpace (QL2 g)] in
include hgA hSc hHeat in
/-- Uniqueness is inherited from the SAME real strong solution, without a new extension. -/
theorem heat_strong_unique (x : QL2 g) (w : ℝ → QL2 g)
    (hw : IsComplexHeatSolution g Ac x w) : EqOn w (fun t => Sc t x) (Ici 0) := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have hr := strong_condition_inverse T A Ac hgA f w hw
  have he := hHeat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 f (fun t => T.symm (w t)) hr
  intro t ht
  calc
    w t = T (T.symm (w t)) := (T.apply_symm_apply _).symm
    _ = T (S t f) := congrArg T (he ht)
    _ = Sc t (T f) := (hSc t f ht).symm

omit gI [CompleteSpace (QL2 g)] in
include hSc hHeat in
/-- Strong initial continuity preserves a whole nonzero interval for every nonzero datum. -/
theorem heat_near_zero (x : QL2 g) (hx : x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → Sc t x ≠ 0 := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have hc := T.continuous.continuousAt.tendsto.comp (hHeat.2.2.2.1 f)
  have he : (fun t => T (S t f)) =ᶠ[𝓝[Ici 0] 0] (fun t => Sc t (T f)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hSc t f ht).symm
  exact near_zero_nonvanishing _ _ (hc.congr' he) hx
omit [CompleteSpace (QL2 g)] in
include hN hUc in
/-- The literal complex lifted energy has the original real physical diagonal. -/
theorem heat_lift_real_energy (t : ℝ) (ht : 0 < t) (f : CovectorL2 g) :
    (complexGraphEnergy B (Uc t (T f)) (Uc t (T f))).re = energy B (U t f) (U t f) := by
  rw [hUc t f ht]
  exact (congrArg Complex.re (hN.2.2.2.2.2 (U t f) (U t f))).trans
    (domain_complexEnergy_re g B H (U t f) (U t f))

omit [CompleteSpace (QL2 g)] in
include hN hUc hSc hHeat in
/-- The mass of the actual positive-time domain lift equals the actual heat path. -/
theorem heat_lift_mass (t : ℝ) (ht : 0 < t) (x : QL2 g) : P (Uc t x) = Sc t x := by
  obtain ⟨f, rfl⟩ := T.surjective x
  calc
    P (Uc t (T f)) = P (V (U t f)) := congrArg P (hUc t f ht)
    _ = T (realize B (U t f)) := hN.2.2.2.2.1 (U t f)
    _ = T (S t f) := congrArg T (hHeat.2.2.2.2.2.2.2.2.2.2.2.2.1 f t ht)
    _ = Sc t (T f) := (hSc t f (le_of_lt ht)).symm

omit [CompleteSpace (QL2 g)] in
include hN hUc hHeat in
/-- Energy monotonicity is transported from the same native graph-domain heat lift. -/
theorem heat_energy_monotone (x : QL2 g) (t s : ℝ) (ht : 0 < t) (hs : t ≤ s) :
    (complexGraphEnergy B (Uc s x) (Uc s x)).re ≤
      (complexGraphEnergy B (Uc t x) (Uc t x)).re := by
  obtain ⟨f, rfl⟩ := T.surjective x
  rw [heat_lift_real_energy (g := g) (hg := hg) (B := B) (H := H) (F := F) (K := K)
    (P := P) (T := T) (V := V) (U := U) (Uc := Uc) hN hUc s (lt_of_lt_of_le ht hs) f,
    heat_lift_real_energy (g := g) (hg := hg) (B := B) (H := H) (F := F) (K := K)
    (P := P) (T := T) (V := V) (U := U) (Uc := Uc) hN hUc t ht f]
  exact hHeat.2.2.2.2.2.2.1 f t ht s hs

omit [CompleteSpace (QL2 g)] in
include hN hUc hHeat in
/-- The sharp physical 2t energy bound keeps its exact normalization. -/
theorem heat_energy_bound (x : QL2 g) (t : ℝ) (ht : 0 < t) :
    2 * t * (complexGraphEnergy B (Uc t x) (Uc t x)).re ≤ ‖x‖ ^ 2 := by
  obtain ⟨f, rfl⟩ := T.surjective x
  rw [heat_lift_real_energy (g := g) (hg := hg) (B := B) (H := H) (F := F) (K := K)
    (P := P) (T := T) (V := V) (U := U) (Uc := Uc) hN hUc t ht f, T.norm_map]
  exact hHeat.2.2.2.2.2.2.2.1 f t ht

omit [CompleteSpace (QL2 g)] in
include hN hUc hSc hHeat in
/-- The full finite-time integral energy identity is inherited on the actual physical norm. -/
theorem heat_interval_energy (x : QL2 g) (s : ℝ) (hs : 0 ≤ s) :
    let e : ℝ → ℝ := fun t =>
      if 0 < t then (complexGraphEnergy B (Uc t x) (Uc t x)).re else 0
    IntervalIntegrable e volume 0 s ∧
      ‖Sc s x‖ ^ 2 + 2 * (∫ t in 0..s, e t) = ‖x‖ ^ 2 := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have heq : (fun t : ℝ => if 0 < t then
      (complexGraphEnergy B (Uc t (T f)) (Uc t (T f))).re else 0) =
      (fun t : ℝ => if 0 < t then energy B (U t f) (U t f) else 0) := by
    funext t
    split_ifs with ht
    · exact heat_lift_real_energy (g := g) (hg := hg) (B := B) (H := H) (F := F) (K := K)
        (P := P) (T := T) (V := V) (U := U) (Uc := Uc) hN hUc t ht f
    · rfl
  have hn : ‖Sc s (T f)‖ = ‖S s f‖ :=
    (congrArg norm (hSc s f hs)).trans (T.norm_map (S s f))
  exact interval_energy_replace _ _ _ _ s _ _ heq hn (T.norm_map f)
    (hHeat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f s hs)

omit gI qComplete in
include hRc hSc hHeat in
/-- Actual positive-ray Bochner integrability and the resolvent Laplace formula. -/
theorem heat_laplace (r : Minimal.Realization.PositiveShift) (x : QL2 g) :
    IntegrableOn (fun t : ℝ => Real.exp (-r.val * t) • Sc t x) (Ici 0) volume ∧
      (∫ t in Ici 0, Real.exp (-r.val * t) • Sc t x) = Rc r x := by
  obtain ⟨f, rfl⟩ := T.surjective x
  have hr := hHeat.2.2.2.2.2.2.2.2.1 r f
  have hh := laplace_transport T S.toFun (fun t => (Sc t).restrictScalars ℝ)
    hSc r.val f (Minimal.Realization.resolvent B W r f) hr.1 hr.2
  exact ⟨hh.1, hh.2.trans (hRc r f).symm⟩

omit qComplete in
include hN hSc in
/-- The original unnormalized physical mass map intertwines the actual heat. -/
theorem heat_physical_apply (t : ℝ) (f : CovectorL2 g) (ht : 0 ≤ t) :
    Sc t (F f) = F (S t f) := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact physical_intertwining_of_normalized T T F F hN.1 hN.1 hY hY
    (S t) (Sc t) (fun f => hSc t f ht) f

omit qComplete in
include hN hUc in
/-- The original unnormalized graph lift intertwines the actual positive-time lift. -/
theorem heat_lift_physical_apply
    (hVreal : ∀ (r : ℝ) (w : complexGraphDomain B), (r : ℂ) • w = r • w)
    (t : ℝ) (f : CovectorL2 g) (ht : 0 < t) : Uc t (F f) = K (U t f) := by
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  exact heat_checked_app% physical_intertwining_of_normalized [
    (CovectorL2 g), (QL2 g), ↥(graphDomain B), ↥(complexGraphDomain B),
    (inferInstance : NormedAddCommGroup (CovectorL2 g)),
    (inferInstance : NormedSpace ℝ (CovectorL2 g)),
    (inferInstance : NormedAddCommGroup (graphDomain B)),
    (inferInstance : NormedSpace ℝ (graphDomain B)), qN,
    (inferInstance : NormedSpace ℝ (QL2 g)), (inferInstance : NormedSpace ℂ (QL2 g)),
    (inferInstance : NormedAddCommGroup (complexGraphDomain B)),
    (inferInstance : NormedSpace ℝ (complexGraphDomain B)),
    (inferInstance : NormedSpace ℂ (complexGraphDomain B)),
    T, V, F, K.toContinuousLinearMap, hN.1, hN.2.1, hY, hVreal, (U t), (Uc t),
    (fun f : CovectorL2 g => hUc t f ht), f]

include hN hSc hHeat in
/-- Actual complex self-adjointness follows from the original real heat and J commutation. -/
theorem heat_selfAdjoint
    (hSJ : ∀ t f, 0 ≤ t → S t (CanonicalMinimalHodgeJOriginal.J0 g hg f) =
      CanonicalMinimalHodgeJOriginal.J0 g hg (S t f))
    (t : ℝ) (ht : 0 ≤ t) : IsSelfAdjoint (Sc t) := by
  exact complex_transport_selfAdjoint T
    (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
    hN.2.2.1 (S t) (hHeat.2.2.1 t ht) (fun f => (hSJ t f ht).symm)
    (Sc t) (fun f => hSc t f ht)

omit qComplete in
include hUc hHeat in
/-- Continuity is in the actual graph norm of the same minimal joint domain. -/
theorem heat_domain_continuous (x : QL2 g) :
    ContinuousOn (fun t : ℝ => Uc t x) (Ioi 0) := by
  obtain ⟨f, rfl⟩ := T.surjective x
  exact (V.continuous.comp_continuousOn (hHeat.2.2.2.2.2.1 f)).congr
    (fun t ht => hUc t f ht)

include hN hHeat hgA hRc hSc hUc in
/-- All fifteen original heat clauses are proved for the actual normalized maps.
The native semigroup is supplied here only with its literal equality to the separately
constructed complex maps; the full construction below produces that semigroup. -/
theorem heat_laws_of_normalized
    (hVreal : ∀ (r : ℝ) (w : complexGraphDomain B), (r : ℂ) • w = r • w)
    (hSJ : ∀ t f, 0 ≤ t → S t (CanonicalMinimalHodgeJOriginal.J0 g hg f) =
      CanonicalMinimalHodgeJOriginal.J0 g hg (S t f))
    (SB : BoundedC0Semigroup (QL2 g)) (hSB : ∀ t x, SB t x = Sc t x) :
    heat_checked_app% HeatLaws [E, eN, eC, eF, M, mT, mC, mI, mH, mS,
      g, qN, qI, qComplete, F, B, gI, K, P, S, U, Ac, Rc, Sc, Uc, SB] := by
  exact heat_operator_and%[hSB,
    (heat_context_app% heat_physical_apply),
    (heat_context_app% heat_lift_physical_apply),
    (heat_context_app% heat_selfAdjoint),
    (heat_context_app% heat_euler_limit),
    (heat_context_app% heat_right_generator),
    (heat_context_app% heat_strong_solution),
    (heat_context_app% heat_strong_unique),
    (fun t x ht => heat_lift_mass (g := g) (hg := hg) (B := B) (H := H) (F := F)
      (K := K) (P := P) (T := T) (V := V) (hN := hN) (W := W) (A := A)
      (S := S) (U := U) (hHeat := hHeat) (Sc := Sc) (hSc := hSc) (Uc := Uc)
      (hUc := hUc) t ht x),
    (heat_context_app% heat_domain_continuous),
    (heat_context_app% heat_energy_monotone),
    (heat_context_app% heat_energy_bound),
    (heat_context_app% heat_interval_energy),
    (heat_context_app% heat_laplace),
    (heat_context_app% heat_near_zero)]

end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
