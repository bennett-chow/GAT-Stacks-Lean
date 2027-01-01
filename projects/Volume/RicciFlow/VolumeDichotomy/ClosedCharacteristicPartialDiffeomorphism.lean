/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSuspendedCharacteristicClock

/-! # Diffeomorphisms between the surviving domains of a time-dependent characteristic flow -/
noncomputable section
open Set Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- The forward and reverse characteristic maps give a genuine smooth equivalence
of precisely those initial and terminal points whose maximal trajectories survive.
There is no completeness assumption on the regular manifold. -/
theorem exists_characteristic_diffeomorphism_on_surviving_domains
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1) (s t : ℝ) :
    ∃ (U V : Opens M) (D : U ≃ₘ⟮I, I⟯ V),
      (∀ x, x ∈ U ↔ t-s ∈ maximalIntegralCurveInterval Z (s,x)) ∧
      (∀ y, y ∈ V ↔ s-t ∈ maximalIntegralCurveInterval Z (t,y)) ∧
      (∀ x : U, (D x).val = (maximalIntegralCurve Z (s,x.val) (t-s)).2) ∧
      ∀ y : V, (D.symm y).val = (maximalIntegralCurve Z (t,y.val) (s-t)).2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain h1
  have sm := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth
  let U (a b : ℝ) : Opens M :=
    ⟨{x | b-a ∈ maximalIntegralCurveInterval Z (a,x)},op.preimage
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  let G (a b : ℝ) (x : M) := (maximalIntegralCurve Z (a,x) (b-a)).2
  have pair (a b : ℝ) (x : U a b) :
      (b,G a b x.val) = maximalIntegralCurve Z (a,x.val) (b-a) := by
    apply Prod.ext
    · rw [maximal_suspended_characteristic_time Z h1 clock (a,x.val) x.property]
      change b = a+(b-a)
      ring
    · rfl
  have round (a b : ℝ) (x : U a b) :
      G a b x.val ∈ U b a ∧ G b a (G a b x.val) = x.val := by
    have hzero : (0 : ℝ) ∈ maximalIntegralCurveInterval Z (a,x.val) :=
      zero_mem_maximalIntegralCurveInterval (h1 _)
    have sum : (b-a)+(a-b) = 0 := by ring
    have hsum : (b-a)+(a-b) ∈ maximalIntegralCurveInterval Z (a,x.val) := by rw [sum]; exact hzero
    constructor
    · change a-b ∈ maximalIntegralCurveInterval Z (b,G a b x.val)
      rw [pair]
      exact (TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        h1 x.property).mpr hsum
    · change (maximalIntegralCurve Z (b,G a b x.val) (a-b)).2 = _
      rw [pair,← TauCeti.maximalIntegralCurve_add h1 x.property hsum,sum,
        maximalIntegralCurve_zero hzero]
  let D (a b : ℝ) (x : U a b) : U b a := ⟨G a b x.val,(round a b x).1⟩
  have sd (a b : ℝ) : ContMDiff I I ∞ (D a b) := by
    apply (ContMDiff.subtypeVal_comp_iff (U b a) _).mp
    intro x
    have loc := sm.contMDiffAt (op.mem_nhds
      (show ((a,x.val),b-a) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from x.property))
    exact contMDiffAt_snd.comp x (loc.comp x
      (((contMDiff_const.prodMk contMDiff_subtype_val).prodMk contMDiff_const).contMDiffAt))
  let e : U s t ≃ U t s :=
    ⟨D s t,D t s,fun x => Subtype.ext (round s t x).2,fun y => Subtype.ext (round t s y).2⟩
  exact ⟨U s t,U t s,⟨e,sd s t,sd t s⟩,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩

end RicciFlow.VolumeDichotomy
