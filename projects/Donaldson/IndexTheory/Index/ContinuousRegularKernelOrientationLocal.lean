import IndexTheory.Index.ContinuousKernelCancellationFrame
import Mathlib.Tactic.Linter

/-! Transfer continuity from the actual augmented-kernel orientation cover
to the actual regular-kernel orientation cover in continuous local frames.
The target is the existing Fredholm cancellation, not a newly chosen field. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousRegularKernelOrientationLocal
open Set Topology Bundle Module
open DifferentialGeometry.Topology.Manifold
open GivenKernelOrientationSection
open GivenKernelOrientationCoordinates
open ContinuousKernelCancellationFrame
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F W V S ιK ιS ιW : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype ιW]
  (A : B → E →L[ℝ] F) (J : B → W →L[ℝ] F)
  (hA : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
  (ZK : VectorBundleCore ℝ B V ιK) (eK : ∀ b, V ≃L[ℝ] (A b).ker)
  (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hKbase : ∀ z, (HK z).val.1 = z.1)
  (hKe : ∀ b v, (HK ⟨b,v⟩).val.2 = (eK b v : E))
  (ZS : VectorBundleCore ℝ B S ιS)
  (eS : ∀ b, S ≃L[ℝ] ((A b).coprod (J b)).ker)
  (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
    (fun b => (A b).coprod (J b)))
  (hSbase : ∀ z, (HS z).val.1 = z.1)
  (hSe : ∀ b v, (HS ⟨b,v⟩).val.2 = (eS b v : E × W))
  {n m : ℕ} (hdimK : finrank ℝ V = n) (hdimS : finrank ℝ S = m)
  (bW : Basis ιW ℝ W) (bV : Basis (Fin n) ℝ V)
  (bK : ∀ b, Basis (Fin n) ℝ (A b).ker)
  (σ : ιW ⊕ Fin n ≃ Fin m)

include HK hKbase hKe HS hSbase hSe bV

/-- Continuity on an actual family of regular points, using continuously
constructed local right inverses and original ambient kernel frames. -/
theorem continuous_along_cancelled
    {X : Type*} [TopologicalSpace X] (f : X → B) (hf : Continuous f)
    (R : X → F →L[ℝ] E)
    (hR : ∀ x, (A (f x)).comp (R x) = ContinuousLinearMap.id ℝ F)
    (hRt : Continuous R) (hJ : Continuous (J ∘ f))
    (k : ∀ x, V ≃L[ℝ] (A (f x)).ker)
    (hk : Continuous (fun x =>
      (A (f x)).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (c : S ≃L[ℝ] W × V)
    (o : ∀ x, Orientation ℝ ((A (f x)).coprod (J (f x))).ker (Fin m))
    (ho : Continuous (alongSection (fun b => (A b).coprod (J b))
      ZS eS hdimS f o)) :
    Continuous (alongSection A ZK eK hdimK f
      (fun x => RegularFredholmKernelOrientation.cancelledOrientation
        (A (f x)) (hA (f x)) (hreg (f x)) (J (f x)) bW (bK (f x)) σ (o x))) := by
  let s := augmentedFrame (A ∘ f) (J ∘ f) R hR k c
  have hs : Continuous (fun x =>
      ((A (f x)).coprod (J (f x))).ker.subtypeL.comp (s x).toContinuousLinearMap) :=
    continuous_augmentedFrame (A ∘ f) (J ∘ f) R hR k c hJ hRt hk
  let g (x : X) : Orientation ℝ S (Fin m) :=
    Orientation.map (Fin m) (s x).symm.toLinearEquiv (o x)
  have hg : Continuous g :=
    continuous_coordinates (fun b => (A b).coprod (J b)) ZS eS
      HS hSbase hSe f hf s hs hdimS o ho
  let : DiscreteTopology (Orientation ℝ S (Fin m)) := ⟨rfl⟩
  have hmodel : Continuous (fun q : Orientation ℝ S (Fin m) =>
      splitInducedOrientation bW bV σ c.symm.toLinearEquiv q) :=
    continuous_of_discreteTopology
  have hv : Continuous (fun x =>
      splitInducedOrientation bW bV σ c.symm.toLinearEquiv (g x)) :=
    hmodel.comp hg
  have hc := continuous_along_of_coordinates A ZK eK HK hKbase hKe f hf k hk hdimK
    (fun x => splitInducedOrientation bW bV σ c.symm.toLinearEquiv (g x)) hv
  apply hc.congr
  intro x
  unfold alongSection
  congr 2
  exact (regular_orientation_coordinates (A ∘ f) (J ∘ f) R hR k c bW bV
    (fun x => bK (f x)) σ (fun x => hA (f x)) (fun x => hreg (f x)) x (o x)).symm

end IndexTheory.Index.ContinuousRegularKernelOrientationLocal
#lint- only unusedArguments simpNF checkType synTaut
