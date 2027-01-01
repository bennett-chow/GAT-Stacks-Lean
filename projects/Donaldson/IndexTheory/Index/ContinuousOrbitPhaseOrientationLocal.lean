import IndexTheory.Index.ContinuousOrbitPhaseFrame
import Mathlib.Tactic.Linter

/-! Continuity of cancellation of the original orbit tangent in actual local
phase-kernel frames, with both original bundle topologies retained. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousOrbitPhaseOrientationLocal
open Set Topology Bundle Module
open DifferentialGeometry.Topology.Manifold
open GivenKernelOrientationSection GivenKernelOrientationCoordinates
open ContinuousOrbitPhaseFrame
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V S ιK ιS : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
  (hw : ∀ b, A b (w b) = 0) (hL : ∀ b, L b (w b) ≠ 0)
  (ZK : VectorBundleCore ℝ B V ιK)
  (eK : ∀ b, V ≃L[ℝ] ((A b).prod (L b)).ker)
  (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
    (fun b => (A b).prod (L b)))
  (hKbase : ∀ z, (HK z).val.1 = z.1)
  (hKe : ∀ b v, (HK ⟨b,v⟩).val.2 = (eK b v : E))
  (ZS : VectorBundleCore ℝ B S ιS) (eS : ∀ b, S ≃L[ℝ] (A b).ker)
  (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hSbase : ∀ z, (HS z).val.1 = z.1)
  (hSe : ∀ b v, (HS ⟨b,v⟩).val.2 = (eS b v : E))
  {n m : ℕ} (hdimK : finrank ℝ V = n) (hdimS : finrank ℝ S = m)
  (bV : Basis (Fin n) ℝ V)
  (bK : ∀ b, Basis (Fin n) ℝ ((A b).prod (L b)).ker)
  (σ : Fin 1 ⊕ Fin n ≃ Fin m)

include HK hKbase hKe HS hSbase hSe bV

theorem continuous_along_phase
    {X : Type*} [TopologicalSpace X] (f : X → B) (hf : Continuous f)
    (hwt : Continuous (w ∘ f))
    (k : ∀ x, V ≃L[ℝ] ((A (f x)).prod (L (f x))).ker)
    (hk : Continuous (fun x =>
      ((A (f x)).prod (L (f x))).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (c : S ≃L[ℝ] ℝ × V)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin m))
    (ho : Continuous (alongSection A ZS eS hdimS f o)) :
    Continuous (alongSection (fun b => (A b).prod (L b)) ZK eK hdimK f
      (fun x => OrbitPhaseOrientation.orientation (A (f x)) (L (f x)) (w (f x))
        (hw (f x)) (hL (f x)) (bK (f x)) σ (o x))) := by
  let s := equationFrame (A ∘ f) (L ∘ f) (w ∘ f)
    (fun x => hw (f x)) (fun x => hL (f x)) k c
  have hs : Continuous (fun x =>
      (A (f x)).ker.subtypeL.comp (s x).toContinuousLinearMap) :=
    continuous_equationFrame (A ∘ f) (L ∘ f) (w ∘ f)
      (fun x => hw (f x)) (fun x => hL (f x)) k c hwt hk
  let g (x : X) : Orientation ℝ S (Fin m) :=
    Orientation.map (Fin m) (s x).symm.toLinearEquiv (o x)
  have hg : Continuous g :=
    continuous_coordinates A ZS eS HS hSbase hSe f hf s hs hdimS o ho
  let : DiscreteTopology (Orientation ℝ S (Fin m)) := ⟨rfl⟩
  have hmodel : Continuous (fun q : Orientation ℝ S (Fin m) =>
      splitInducedOrientation (Basis.singleton (Fin 1) ℝ) bV σ c.symm.toLinearEquiv q) :=
    continuous_of_discreteTopology
  have hv : Continuous (fun x =>
      splitInducedOrientation (Basis.singleton (Fin 1) ℝ) bV σ c.symm.toLinearEquiv (g x)) :=
    hmodel.comp hg
  have hc := continuous_along_of_coordinates (fun b => (A b).prod (L b)) ZK eK
    HK hKbase hKe f hf k hk hdimK
    (fun x => splitInducedOrientation (Basis.singleton (Fin 1) ℝ)
      bV σ c.symm.toLinearEquiv (g x)) hv
  apply hc.congr
  intro x
  unfold alongSection
  congr 2
  exact (orientation_coordinates (A ∘ f) (L ∘ f) (w ∘ f)
    (fun x => hw (f x)) (fun x => hL (f x)) k c bV
    (fun x => bK (f x)) σ x (o x)).symm

end IndexTheory.Index.ContinuousOrbitPhaseOrientationLocal
#lint- only unusedArguments simpNF checkType synTaut
