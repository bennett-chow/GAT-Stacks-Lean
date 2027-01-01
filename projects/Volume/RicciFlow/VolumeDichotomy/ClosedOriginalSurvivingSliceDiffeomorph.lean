/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalClockFiberSmoothness
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalClock

/-! # Maximal characteristic diffeomorphisms between the original physical slices -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The maximal flow, on exactly the points that reach the other time, is a
diffeomorphism between open parts of the two prescribed original slices. Its inverse
is the negative-time flow even when the endpoints lie in different original charts. -/
theorem original_surviving_slice_diffeomorph
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) (T : Set ℝ) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V (s : T) := P.originalAtlasSliceDomain σ K s n
    ∀ (e : (s : T) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (e s x) = (x.val : F.regularPart))
      (_ : ∀ s, range (e s) = {z | CoveredSpacetime.clock z = s})
      (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1) (s t : T),
      ∃ (U : Opens (V s)) (W : Opens (V t)) (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W),
        (∀ x, x ∈ U ↔ (t : ℝ) - s ∈ maximalIntegralCurveInterval Z (e s x)) ∧
        (∀ y, y ∈ W ↔ (s : ℝ) - t ∈ maximalIntegralCurveInterval Z (e t y)) ∧
        (∀ x : U, e t (D x).val = maximalIntegralCurve Z (e s x.val) ((t : ℝ)-s)) ∧
        ∀ y : W, e s (D.symm y).val = maximalIntegralCurve Z (e t y.val) ((s : ℝ)-t) := by
  classical
  intro F A X J V e native fiber Z smooth unit s t
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain h1
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth
  have emb (a : T) := P.original_clock_fiber_inclusion_contMDiff σ K conc a n (e a) (native a)
  let U (a b : T) : Opens (V a) :=
    ⟨{x | (b : ℝ) - a ∈ maximalIntegralCurveInterval Z (e a x)},
      op.preimage ((emb a).continuous.prodMk continuous_const)⟩
  let Φ (a b : T) (x : U a b) := maximalIntegralCurve Z (e a x.val) ((b : ℝ)-a)
  have endpoint (a b : T) (x : U a b) : Φ a b x ∈ range (e b) := by
    rw [fiber]
    have src : CoveredSpacetime.clock (e a x.val) = a :=
      (congrArg (fun p : F.regularPart => (p.val.time : ℝ)) (native a x.val)).trans
        x.val.val.time_val
    change CoveredSpacetime.clock (maximalIntegralCurve Z (e a x.val) _) = b
    rw [maximal_characteristic_physical_clock Z smooth _ (CoveredRegularSpacetime.contMDiff_clock
      conc) unit _ x.property, src]
    ring
  choose dst hit using endpoint
  have back (a b : T) (x : U a b) : dst a b x ∈ U b a ∧
      maximalIntegralCurve Z (e b (dst a b x)) ((a : ℝ)-b) = e a x.val := by
    have zero := zero_mem_maximalIntegralCurveInterval (h1 (e a x.val))
    have sum : ((b : ℝ)-a)+(a-b) = 0 := by ring
    have ok : ((b : ℝ)-a)+(a-b) ∈ maximalIntegralCurveInterval Z (e a x.val) := by
      rw [sum]
      exact zero
    change ((a : ℝ)-b ∈ maximalIntegralCurveInterval Z (e b (dst a b x))) ∧ _
    rw [hit]
    exact ⟨(TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff h1 x.property).mpr ok,
      (TauCeti.maximalIntegralCurve_add h1 x.property ok).symm.trans
        ((congrArg (maximalIntegralCurve Z (e a x.val)) sum).trans
          (maximalIntegralCurve_zero zero))⟩
  let D (a b : T) (x : U a b) : U b a := ⟨dst a b x,(back a b x).1⟩
  have round (a b : T) (x : U a b) : D b a (D a b x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    apply SliceManifold.val_injective
    rw [← native a, ← native a]
    apply congrArg CoveredRegularSpacetime.nativePoint
    exact (hit b a (D a b x)).trans (back a b x).2
  have sd (a b : T) : ContMDiff (𝓡 n) (𝓡 n) ∞ (D a b) := by
    apply (ContMDiff.subtypeVal_comp_iff (U b a) _).mp
    apply (P.original_clock_fiber_contMDiff_iff σ K conc b n (𝓡 n) (e b) (native b) _).mpr
    have agree : e b ∘ (Subtype.val ∘ D a b) = Φ a b := funext (hit a b)
    rw [agree]
    intro x
    have loc := joint.contMDiffAt (op.mem_nhds
      (show (e a x.val,(b : ℝ)-a) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from x.property))
    exact loc.comp x ((((emb a).comp contMDiff_subtype_val).prodMk contMDiff_const).contMDiffAt)
  exact ⟨U s t,U t s,⟨⟨D s t,D t s,round s t,round t s⟩,sd s t,sd t s⟩,
    fun _ => Iff.rfl,fun _ => Iff.rfl,hit s t,hit t s⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
