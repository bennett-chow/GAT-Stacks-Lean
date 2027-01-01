/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalMinimalHodgeJ
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalStatement

/-! Exact original-family proof assembly.
The Air realization existence remains a visible premise. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJProof
open CanonicalMinimalHodgeJ
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [local instance] CanonicalMinimalHodgeJ.realManifoldInstance
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Complete original core clause with the actual alternating-form and physical maps. -/
theorem coreContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.CoreContract g hg B (coreAction g B hB) :=
  ⟨coreAction_asCovector g B hB, coreAction_sq g B hB, coreAction_support g B hB,
    coreAction_hodgeHeat g hg B hB, coreAction_one g B hB,
    coreAction_oneL2 g hg B hB, coreAction_energy g hg B hB,
    coreAction_graph_inner g hg B hB hF⟩

private theorem energy_add_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (u v w : graphDomain B) :
    Minimal.energy B (u + v) w = Minimal.energy B u w + Minimal.energy B v w :=
  congrArg (fun f : graphDomain B →L[ℝ] ℝ => f w) ((Minimal.energy B).map_add u v)

private theorem energy_smul_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (t : ℝ) (u v : graphDomain B) :
    Minimal.energy B (t • u) v = t * Minimal.energy B u v :=
  congrArg (fun f : graphDomain B →L[ℝ] ℝ => f v) ((Minimal.energy B).map_smul t u)

private theorem energy_add_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (u v w : graphDomain B) :
    Minimal.energy B u (v + w) = Minimal.energy B u v + Minimal.energy B u w :=
  (Minimal.energy B u).map_add v w

private theorem energy_smul_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (t : ℝ) (u v : graphDomain B) :
    Minimal.energy B u (t • v) = t * Minimal.energy B u v :=
  (Minimal.energy B u).map_smul t v


private theorem complex_pair_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp

private theorem complex_pair_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp

private theorem complex_pair_conj (a b : ℝ) :
    star ((a : ℂ) + Complex.I * (b : ℂ)) = (a : ℂ) + Complex.I * ((-b : ℝ) : ℂ) := by
  simp

private theorem complex_left_scale (c : ℂ) (a b : ℝ) :
    ((c.re * a + c.im * b : ℝ) : ℂ) + Complex.I * ((c.re * b - c.im * a : ℝ) : ℂ) =
      star c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

private theorem complex_right_scale (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.re * b + c.im * a : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Hermitian conjugate symmetry uses the produced skew action, with the original sign. -/
theorem complexEnergy_conj (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u v : graphDomain B) :
    star (CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u v) =
      CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) v u := by
  let H := graphJEquiv g hg B hB hF
  have hr := energy_symm g B u v
  have hi : Minimal.energy B (H v) u = -Minimal.energy B (H u) v :=
    (graphJ_energy_skew g hg B hB hF v u).trans
      (congrArg Neg.neg (energy_symm g B v (H u)))
  exact (complex_pair_conj (Minimal.energy B u v) (Minimal.energy B (H u) v)).trans
    (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) hr hi.symm)

/-- The diagonal Hermitian energy is exactly the physical real Hodge energy. -/
theorem complexEnergy_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u u =
      (Minimal.energy B u u : ℂ) := by
  have h := congrArg (fun b : ℝ => (Minimal.energy B u u : ℂ) + Complex.I * (b : ℂ))
    (graphJ_energy_self g hg B hB hF u)
  exact h.trans (by simp)

/-- The Hermitian form is unchanged by the actual minimal-domain J. -/
theorem complexEnergy_invariant (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u v : graphDomain B) :
    CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF)
      (graphJEquiv g hg B hB hF u) (graphJEquiv g hg B hB hF v) =
      CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u v :=
  congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ))
    (graphJ_energy g hg B hB hF u v)
    (graphJ_energy g hg B hB hF (graphJEquiv g hg B hB hF u) v)

private theorem generic_complex_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : V →ₗ[ℝ] V) (F : V → V → ℝ)
    (hadd : ∀ u v w, F (u + v) w = F u w + F v w)
    (hsmul : ∀ t u v, F (t • u) v = t * F u v)
    (hsq : ∀ u v, F (H (H u)) v = -F u v) (c : ℂ) (u v : V) :
    (F (c.re • u + c.im • H u) v : ℂ) +
        Complex.I * (F (H (c.re • u + c.im • H u)) v : ℂ) =
      star c * ((F u v : ℂ) + Complex.I * (F (H u) v : ℂ)) := by
  rw [H.map_add, H.map_smul, H.map_smul, hadd, hadd,
    hsmul, hsmul, hsmul, hsmul, hsq]
  simpa only [mul_neg, ← sub_eq_add_neg] using complex_left_scale c (F u v) (F (H u) v)

/-- Conjugate linearity for the literal complex scalar action on the real minimal domain. -/
theorem complexEnergy_smul_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (c : ℂ) (u v : graphDomain B) :
    CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF)
      (CanonicalMinimalHodgeJOriginal.complexScale (graphJEquiv g hg B hB hF) c u) v =
      star c * CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u v := by
  apply generic_complex_left (graphJEquiv g hg B hB hF).toLinearMap
    (fun u v => Minimal.energy B u v) (energy_add_left g B) (energy_smul_left g B) _ c u v
  intro a b
  exact (graphJ_energy_skew g hg B hB hF (graphJEquiv g hg B hB hF a) b).trans
    (congrArg Neg.neg (graphJ_energy g hg B hB hF a b))

/-- Linearity in the second argument has the matching positive-i convention. -/
theorem complexEnergy_smul_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (c : ℂ) (u v : graphDomain B) :
    CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u
      (CanonicalMinimalHodgeJOriginal.complexScale (graphJEquiv g hg B hB hF) c v) =
      c * CanonicalMinimalHodgeJOriginal.complexEnergy B (graphJEquiv g hg B hB hF) u v := by
  let H := graphJEquiv g hg B hB hF
  let a := Minimal.energy B u v
  let b := Minimal.energy B (H u) v
  have hskew : Minimal.energy B u (H v) = -b := by
    have h := graphJ_energy_skew g hg B hB hF u v
    change b = -Minimal.energy B u (H v) at h
    linarith
  have hr : Minimal.energy B u (CanonicalMinimalHodgeJOriginal.complexScale H c v) =
      c.re * a - c.im * b := by
    calc
      _ = c.re * a + c.im * Minimal.energy B u (H v) :=
        (energy_add_right g B u _ _).trans
          (congrArg₂ (fun x y : ℝ => x + y) (energy_smul_right g B c.re u v)
            (energy_smul_right g B c.im u (H v)))
      _ = c.re * a - c.im * b := by rw [hskew]; ring
  have hi : Minimal.energy B (H u) (CanonicalMinimalHodgeJOriginal.complexScale H c v) =
      c.re * b + c.im * a :=
    (energy_add_right g B (H u) _ _).trans
      ((congrArg₂ (fun x y : ℝ => x + y) (energy_smul_right g B c.re (H u) v)
        (energy_smul_right g B c.im (H u) (H v))).trans
        (congrArg (fun x => c.re * b + c.im * x) (graphJ_energy g hg B hB hF u v)))
  exact (congrArg₂ (fun x y : ℝ => (x : ℂ) + Complex.I * (y : ℂ)) hr hi).trans
    (complex_right_scale c a b)

private theorem clm_eq_isometry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : V →L[ℝ] V) (H : V ≃ₗᵢ[ℝ] V) (h : ∀ u, K u = H u) :
    K = H.toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext h

/-- The native continuous-map uniqueness in the original family's explicit coercions. -/
theorem original_domain_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (K : graphDomain B →L[ℝ] graphDomain B)
    (hK : ∀ α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
      K (coreInclusion B α) = coreInclusion B (coreAction g B hB α)) :
    K = (graphJEquiv g hg B hB hF).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply clm_eq_isometry K (graphJEquiv g hg B hB hF)
  intro u
  apply congrFun (hF.2.1.equalizer K.continuous (graphJEquiv g hg B hB hF).continuous ?_) u
  funext α
  exact (hK α).trans (graphJ_core g hg B hB hF α).symm

-- This syntax extracts an actual conjunct from the unchanged imported proposition.
-- It constructs only a type expression; every following proof is checked by Lean's kernel.
open Lean Elab Term Meta in
/-- Select a literal conjunct type from the unchanged imported original proposition. -/
elab "original_conjunct% " t:term " at " n:num : term => do
  let e ← elabTermEnsuringType t (mkSort .zero)
  let mut e ← whnf e
  for _ in [:n.getNat] do
    unless e.isAppOfArity ``And 2 do
      throwError "expected a right-associated conjunction"
    e ← whnf e.appArg!
  if e.isAppOfArity ``And 2 then return e.appFn!.appArg!
  else return e

private theorem domainClause0 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 0 := by
  exact graphJ_core g hg B hB hF

private theorem domainClause1 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 1 := by
  exact realize_graphJ g hg B hB hF

private theorem domainClause2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 2 := by
  exact graphJEquiv_sq g hg B hB hF

private theorem domainClause3 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 3 := by
  exact graphJEquiv_symm g hg B hB hF

private theorem domainClause4 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 4 := by
  exact graphJ_energy g hg B hB hF

private theorem domainClause5 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 5 := by
  intro u
  exact (energy_diagonal g B _).symm.trans
    ((graphJ_energy g hg B hB hF u u).trans (energy_diagonal g B u))

private theorem domainClause6 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 6 := by
  exact graphJ_range g hg B hB hF

private theorem domainClause7 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 7 := by
  intro α u hα
  exact graphJ_tendsto_core g hg B hB hF α u hα

private theorem domainClause8 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 8 := by
  intro K hK
  apply DFunLike.ext
  intro u
  apply congrFun (hF.2.1.equalizer K.continuous (graphJEquiv g hg B hB hF).continuous ?_) u
  funext α
  exact (hK α).trans (graphJ_core g hg B hB hF α).symm

private theorem domainClause9 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 9 := by
  exact complexEnergy_invariant g hg B hB hF

private theorem domainClause10 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 10 := by
  exact complexEnergy_conj g hg B hB hF

private theorem domainClause11 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 11 := by
  exact complexEnergy_self g hg B hB hF

private theorem domainClause12 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 12 := by
  exact complexEnergy_smul_left g hg B hB hF

private theorem domainClause13 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    original_conjunct% (CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF)) at 13 := by
  exact complexEnergy_smul_right g hg B hB hF

/-- The complete original minimal graph, approximation and Hermitian conclusions. -/
theorem domainContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.DomainContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF) :=
  ⟨domainClause0 g hg B hB hF,
    domainClause1 g hg B hB hF,
    domainClause2 g hg B hB hF,
    domainClause3 g hg B hB hF,
    domainClause4 g hg B hB hF,
    domainClause5 g hg B hB hF,
    domainClause6 g hg B hB hF,
    domainClause7 g hg B hB hF,
    domainClause8 g hg B hB hF,
    domainClause9 g hg B hB hF,
    domainClause10 g hg B hB hF,
    domainClause11 g hg B hB hF,
    domainClause12 g hg B hB hF,
    domainClause13 g hg B hB hF⟩

/-- The actual measurable covector quotient intertwines the same minimal-domain action. -/
theorem physicalContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.PhysicalContract g hg B (graphJEquiv g hg B hB hF) := by
  refine ⟨CanonicalCovectorJ.physicalQuotientLaws g hg, ?_⟩
  intro c hc
  let := CanonicalCovectorJ.physicalNormedAddCommGroup g c hc
  let := CanonicalCovectorJ.physicalNormedSpace g c hc
  let R := CanonicalCovectorJ.physicalRealization g c hc
  let Jq := CanonicalCovectorJ.physicalJ g hg.1 c hc
  let H := graphJEquiv g hg B hB hF
  have he (u : graphDomain B) : R (realize B (H u)) = Jq (R (realize B u)) :=
    (congrArg R (realize_graphJ g hg B hB hF u)).trans
      (CanonicalCovectorJ.physicalJ_realization g hg.1 c hc (realize B u)).symm
  refine ⟨he, ?_⟩
  intro q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨H u, he u⟩
  · rintro ⟨u, hu⟩
    refine ⟨H.symm u, Jq.injective ?_⟩
    calc
      Jq (R (realize B (H.symm u))) = R (realize B (H (H.symm u))) := (he _).symm
      _ = R (realize B u) := congrArg (fun v => R (realize B v)) (H.apply_symm_apply u)
      _ = Jq q := hu

/-- The native physical J is skew-adjoint, including degenerate original manifolds. -/
theorem l2J_inner_skew (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (x y : CovectorL2 g) :
    ⟪CanonicalMinimalHodgeJOriginal.J0 g hg x, y⟫_ℝ =
      -⟪x, CanonicalMinimalHodgeJOriginal.J0 g hg y⟫_ℝ := by
  have h := (CanonicalCovectorJ.l2JEquiv g hg.1).inner_map_eq_flip x y
  rw [CanonicalCovectorJ.l2JEquiv_symm, inner_neg_right] at h
  exact h

private theorem shiftedPair_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : CoreMaps g) (r : Minimal.Realization.PositiveShift) (u v : graphDomain B) :
    Minimal.Realization.shiftedPair B r u v =
      Minimal.energy B u v + (r : ℝ) * ⟪realize B u, realize B v⟫_ℝ := rfl

/-- The actual shifted bilinear form has the produced skew action. -/
theorem shiftedPair_skew (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (r : Minimal.Realization.PositiveShift) (u v : graphDomain B) :
    Minimal.Realization.shiftedPair B r (graphJEquiv g hg B hB hF u) v =
      -Minimal.Realization.shiftedPair B r u (graphJEquiv g hg B hB hF v) := by
  let H := graphJEquiv g hg B hB hF
  have he := graphJ_energy_skew g hg B hB hF u v
  have hp : ⟪realize B (H u), realize B v⟫_ℝ = -⟪realize B u, realize B (H v)⟫_ℝ := by
    exact (congrArg₂ (fun x y : CovectorL2 g => ⟪x, y⟫_ℝ)
      (realize_graphJ g hg B hB hF u) rfl).trans
      ((l2J_inner_skew g hg (realize B u) (realize B v)).trans
        (congrArg (fun y : CovectorL2 g => -⟪realize B u, y⟫_ℝ)
          (realize_graphJ g hg B hB hF v).symm))
  rw [shiftedPair_apply, shiftedPair_apply, he, hp]
  ring

/-- Variational uniqueness produces commutation for the SAME supplied resolvent. -/
theorem variational_commute (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B)
    (hW : Minimal.Realization.VariationalResolvent B W)
    (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) :
    graphJEquiv g hg B hB hF (W r f) = W r (CanonicalMinimalHodgeJOriginal.J0 g hg f) := by
  apply hW.2.2 r (CanonicalMinimalHodgeJOriginal.J0 g hg f)
  intro v
  rw [shiftedPair_skew, hW.2.1, realize_graphJ]
  exact (l2J_inner_skew g hg f (realize B v)).symm

/-- The literal physical resolvent commutes after applying the SAME realization. -/
theorem resolvent_commute (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B)
    (hW : Minimal.Realization.VariationalResolvent B W)
    (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) :
    CanonicalMinimalHodgeJOriginal.J0 g hg (Minimal.Realization.resolvent B W r f) =
      Minimal.Realization.resolvent B W r (CanonicalMinimalHodgeJOriginal.J0 g hg f) :=
  (realize_graphJ g hg B hB hF (W r f)).symm.trans
    (congrArg (realize B) (variational_commute g hg B hB hF W hW r f))


/-- The physical action squares to minus identity on its existing completion. -/
theorem l2J_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (f : CovectorL2 g) :
    CanonicalMinimalHodgeJOriginal.J0 g hg (CanonicalMinimalHodgeJOriginal.J0 g hg f) = -f :=
  CanonicalCovectorJ.l2J_sq g hg.1 f

/-- The produced minimal action preserves the actual weak operator graph. -/
theorem operator_graph_forward (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A) (x y : CovectorL2 g)
    (hxy : (x, y) ∈ A.graph) :
    (CanonicalMinimalHodgeJOriginal.J0 g hg x,
      CanonicalMinimalHodgeJOriginal.J0 g hg y) ∈ A.graph := by
  have hgraph := hA.2.2.2.2.2.2.1
  obtain ⟨u, hu, he⟩ := (hgraph x y).mp hxy
  apply (hgraph _ _).mpr
  refine ⟨graphJEquiv g hg B hB hF u, ?_, ?_⟩
  · exact (realize_graphJ g hg B hB hF u).trans (congrArg _ hu)
  · intro v
    rw [graphJ_energy_skew, he, realize_graphJ]
    exact (l2J_inner_skew g hg y (realize B v)).symm

/-- Both directions use the same graph and the actual square-minus-one identity. -/
theorem operator_graph (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A) (x y : CovectorL2 g) :
    (x, y) ∈ A.graph ↔ (CanonicalMinimalHodgeJOriginal.J0 g hg x,
      CanonicalMinimalHodgeJOriginal.J0 g hg y) ∈ A.graph := by
  constructor
  · exact operator_graph_forward g hg B hB hF W A hA x y
  · intro h
    have hh := operator_graph_forward g hg B hB hF W A hA _ _ h
    rw [l2J_sq, l2J_sq] at hh
    simpa only [Prod.neg_mk, neg_neg] using A.graph.neg_mem hh

/-- Domain membership is derived from the actual graph, without assuming invariance. -/
theorem operator_domain (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A) (x : CovectorL2 g) :
    x ∈ A.domain ↔ CanonicalMinimalHodgeJOriginal.J0 g hg x ∈ A.domain := by
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, (operator_graph g hg B hB hF W A hA x y).mp hy⟩
  · rintro ⟨y, hy⟩
    let J := CanonicalMinimalHodgeJOriginal.J0 g hg
    refine ⟨J.symm y, (operator_graph g hg B hB hF W A hA x (J.symm y)).mpr ?_⟩
    simpa only [show CanonicalMinimalHodgeJOriginal.J0 g hg = J from rfl,
      LinearIsometryEquiv.apply_symm_apply] using hy

/-- The full original operator and resolvent application, sharing all witnesses. -/
theorem resolventApplication (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.ResolventApplication g hg B (graphJEquiv g hg B hB hF) := by
  constructor
  · intro W hW r f
    exact ⟨variational_commute g hg B hB hF W hW r f,
      resolvent_commute g hg B hB hF W hW r f⟩
  · intro W A hA
    exact ⟨operator_graph g hg B hB hF W A hA,
      operator_domain g hg B hB hF W A hA⟩

private theorem linear_commute_powers {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →ₗ[ℝ] V) (T : V →L[ℝ] V) (h : ∀ x, J (T x) = T (J x))
    (n : ℕ) (x : V) : J ((T ^ n) x) = (T ^ n) (J x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

/-- The literal backward-Euler step inherits the derived resolvent commutation. -/
theorem euler_commute (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B)
    (hW : Minimal.Realization.VariationalResolvent B W)
    (t : Minimal.Realization.PositiveShift) (n : ℕ) (f : CovectorL2 g) :
    CanonicalMinimalHodgeJOriginal.J0 g hg (Minimal.Realization.eulerStep B W t n f) =
      Minimal.Realization.eulerStep B W t n (CanonicalMinimalHodgeJOriginal.J0 g hg f) := by
  unfold Minimal.Realization.eulerStep
  dsimp only
  rw [smul_apply, smul_apply, map_smul, resolvent_commute g hg B hB hF W hW]

/-- Whole-rate convergence produces the actual semigroup commutation at positive time. -/
theorem heat_commute_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hW : Minimal.Realization.ResolventContract B W A)
    (hS : Minimal.Realization.HeatContract B W A S U)
    (t : ℝ) (f : CovectorL2 g) (ht : 0 < t) :
    CanonicalMinimalHodgeJOriginal.J0 g hg (S t f) =
      S t (CanonicalMinimalHodgeJOriginal.J0 g hg f) := by
  let J := CanonicalMinimalHodgeJOriginal.J0 g hg
  have he (n : ℕ) : J (((Minimal.Realization.eulerStep B W ⟨t, ht⟩ n) ^ (n + 1)) f) =
      ((Minimal.Realization.eulerStep B W ⟨t, ht⟩ n) ^ (n + 1)) (J f) :=
    linear_commute_powers J.toLinearMap _ (euler_commute g hg B hB hF W hW.1 _ n) _ f
  have hleft := J.continuous.tendsto (S t f) |>.comp (hS.1 ⟨t, ht⟩ f)
  have hright := hS.1 ⟨t, ht⟩ (J f)
  apply tendsto_nhds_unique hleft
  exact hright.congr' (Filter.Eventually.of_forall fun n => (he n).symm)

/-- Initial trace and the positive-time law include time zero on the same semigroup. -/
theorem heat_commute (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hW : Minimal.Realization.ResolventContract B W A)
    (hS : Minimal.Realization.HeatContract B W A S U)
    (t : ℝ) (f : CovectorL2 g) (ht : 0 ≤ t) :
    CanonicalMinimalHodgeJOriginal.J0 g hg (S t f) =
      S t (CanonicalMinimalHodgeJOriginal.J0 g hg f) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    rw [S.apply_zero]
    rfl
  · exact heat_commute_pos g hg B hB hF W A S U hW hS t f h

/-- The actual positive-time minimal-domain lift is recovered by injective realization. -/
theorem heat_lift_commute (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hW : Minimal.Realization.ResolventContract B W A)
    (hS : Minimal.Realization.HeatContract B W A S U)
    (t : ℝ) (f : CovectorL2 g) (ht : 0 < t) :
    graphJEquiv g hg B hB hF (U t f) = U t (CanonicalMinimalHodgeJOriginal.J0 g hg f) := by
  have hlift := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply hF.2.2.1
  rw [realize_graphJ, hlift f t ht, hlift _ t ht]
  exact heat_commute_pos g hg B hB hF W A S U hW hS t f ht

/-- The complete original heat clause retains its literal conditional realization inputs. -/
theorem heatApplication (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.HeatApplication g hg B (graphJEquiv g hg B hB hF) := by
  intro W A S U hW hS
  exact ⟨heat_commute g hg B hB hF W A S U hW hS,
    heat_lift_commute g hg B hB hF W A S U hW hS⟩

/-- All five action clauses hold for one produced pair of core and minimal-domain maps. -/
theorem actionContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    CanonicalMinimalHodgeJOriginal.ActionContract g hg B (coreAction g B hB)
      (graphJEquiv g hg B hB hF) :=
  ⟨coreContract g hg B hB hF, domainContract g hg B hB hF,
    physicalContract g hg B hB hF, resolventApplication g hg B hB hF,
    heatApplication g hg B hB hF⟩

/-- The actual physical minimal-form producer supplies the same data in both clauses. -/
theorem nativeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) :
    CanonicalMinimalHodgeJOriginal.NativeContract g hg := by
  constructor
  · intro B hB
    exact ⟨coreAction g B hB.1, graphJEquiv g hg B hB.1 hB.2.2.1,
      actionContract g hg B hB.1 hB.2.2.1⟩
  · obtain ⟨B, hB, hclose, hF, hG⟩ := (physicalMinimalHodgeForm g).2
    exact ⟨B, coreAction g B hB, graphJEquiv g hg B hB hF,
      ⟨hB, hclose, hF, hG⟩, actionContract g hg B hB hF⟩

/-- The Air realization premise is used literally, without assuming its J commutation. -/
theorem conditionalRealization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) :
    CanonicalMinimalHodgeJOriginal.ConditionalRealization g hg := by
  intro hAir
  obtain ⟨B, hB, hclose, hF, hG⟩ := (physicalMinimalHodgeForm g).2
  obtain ⟨W, A, S, U, hA, hW, hS⟩ := hAir B hB hF hG
  exact ⟨B, coreAction g B hB, graphJEquiv g hg B hB hF, W, A, S, U,
    ⟨hB, hclose, hF, hG⟩, actionContract g hg B hB hF, hA, hW, hS,
    variational_commute g hg B hB hF W hW.1,
    operator_graph g hg B hB hF W A hA,
    heat_commute g hg B hB hF W A S U hW hS,
    heat_lift_commute g hg B hB hF W A S U hW hS⟩

/-- Every original geometry, including rank zero and Empty, has the entire native family. -/
theorem geometricFamily : CanonicalMinimalHodgeJOriginal.GeometricFamily.{uE,uM} := by
  intro E _ _ _ M _ _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  intro g hg
  exact ⟨nativeContract g hg, conditionalRealization g hg⟩

end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJProof
