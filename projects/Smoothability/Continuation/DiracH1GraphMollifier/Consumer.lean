import Continuation.DiracH1GraphMollifier.All
import Continuation.DiracL2Cutoff.All

/-! Actual chiral-fiber consumers of the same-mollifier four-limit producer.
These remain Euclidean consumers with genuine weak-equation hypotheses. -/
noncomputable section
open MeasureTheory Filter Set IndexTheory.Index
open scoped ContDiff Topology
namespace Smoothability.DiracH1GraphMollifierConsumer
attribute [local instance] SpinSpinCCompatibility.energyResolventCompatibility_positive_norm
  SpinSpinCCompatibility.energyResolventCompatibility_positive_inner
  SpinSpinCCompatibility.energyResolventCompatibility_positive_real
  SpinSpinCCompatibility.energyResolventCompatibility_negative_norm
  SpinSpinCCompatibility.energyResolventCompatibility_negative_inner
  SpinSpinCCompatibility.energyResolventCompatibility_negative_real
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "dirs" => (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ))

example (U : Lp Spin4.positiveSpinors 2 (volume : Measure E))
    (Uj : Fin 4 → Lp Spin4.positiveSpinors 2 (volume : Measure E))
    (F : Lp Spin4.negativeSpinors 2 (volume : Measure E))
    (Fj : Fin 4 → Lp Spin4.negativeSpinors 2 (volume : Measure E))
    (hU : ∀ j (L : Spin4.positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : Spin4.negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (a : Fin 4 → E → Spin4.positiveSpinors →L[ℝ] Spin4.negativeSpinors)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (b : E → Spin4.positiveSpinors →L[ℝ] Spin4.negativeSpinors)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume a b dirs U F)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    ∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder a b dirs
          (IndexTheory.Index.L2ApproximateIdentity.mollify volume ρ ε U)) x (dirs j)) - ⇑(Fj j))
        2 volume) (𝓝[>] 0) (𝓝 0) :=
  (IndexTheory.Index.H1GraphMollifier.tendsto_h1_graph_mollify
    U Uj F Fj hU hF ha hac hb hbc hw hρ hc hn hm).2.2.2

example (U : Lp Spin4.negativeSpinors 2 (volume : Measure E))
    (Uj : Fin 4 → Lp Spin4.negativeSpinors 2 (volume : Measure E))
    (F : Lp Spin4.positiveSpinors 2 (volume : Measure E))
    (Fj : Fin 4 → Lp Spin4.positiveSpinors 2 (volume : Measure E))
    (hU : ∀ j (L : Spin4.negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : Spin4.positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (a : Fin 4 → E → Spin4.negativeSpinors →L[ℝ] Spin4.positiveSpinors)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (b : E → Spin4.negativeSpinors →L[ℝ] Spin4.positiveSpinors)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume a b dirs U F)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    ∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder a b dirs
          (IndexTheory.Index.L2ApproximateIdentity.mollify volume ρ ε U)) x (dirs j)) - ⇑(Fj j))
        2 volume) (𝓝[>] 0) (𝓝 0) :=
  (IndexTheory.Index.H1GraphMollifier.tendsto_h1_graph_mollify
    U Uj F Fj hU hF ha hac hb hbc hw hρ hc hn hm).2.2.2

end Smoothability.DiracH1GraphMollifierConsumer
