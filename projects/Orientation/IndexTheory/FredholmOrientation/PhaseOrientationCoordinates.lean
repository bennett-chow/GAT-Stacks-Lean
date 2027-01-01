import IndexTheory.Index.ContinuousOrbitPhaseFrame
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linter

/-! Local constancy of the cancelled orientation in actual continuous phase
coordinates. This is the coordinate step needed before comparing a moduli
atlas's tangent changes. It requires no supplied phase-kernel bundle. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.PhaseOrientationCoordinates

open Set Topology Bundle Module IndexTheory.Index
open DifferentialGeometry.Topology.Manifold
open GivenKernelOrientationSection GivenKernelOrientationCoordinates ContinuousOrbitPhaseFrame
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B X E F V S ι : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The phase-coordinate ray is locally constant after cancelling the SAME
positive orbit vector. Kernel membership and transversality are only needed
along the chart map f, not everywhere on the original invariant base. -/
theorem locally_constant_along
    (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
    (Z : VectorBundleCore ℝ B S ι) (e : ∀ b, S ≃L[ℝ] (A b).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b, v⟩).val.2 = (e b v : E))
    {n m : ℕ} (hdim : finrank ℝ S = m)
    (bV : Basis (Fin n) ℝ V)
    (f : X → B) (hf : Continuous f) (hwt : Continuous (w ∘ f))
    (hw : ∀ x, A (f x) (w (f x)) = 0) (hL : ∀ x, L (f x) (w (f x)) ≠ 0)
    (k : ∀ x, V ≃L[ℝ] ((A (f x)).prod (L (f x))).ker)
    (hk : Continuous (fun x =>
      ((A (f x)).prod (L (f x))).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (c : S ≃L[ℝ] ℝ × V)
    (bK : ∀ x, Basis (Fin n) ℝ ((A (f x)).prod (L (f x))).ker)
    (σ : Fin 1 ⊕ Fin n ≃ Fin m)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin m))
    (ho : Continuous (alongSection A Z e hdim f o)) :
    IsLocallyConstant (fun x => Orientation.map (Fin n) (k x).symm.toLinearEquiv
      (OrbitPhaseOrientation.orientation (A (f x)) (L (f x)) (w (f x))
        (hw x) (hL x) (bK x) σ (o x))) := by
  let s := equationFrame (A ∘ f) (L ∘ f) (w ∘ f)
    hw hL k c
  have hs : Continuous (fun x => (A (f x)).ker.subtypeL.comp (s x).toContinuousLinearMap) :=
    continuous_equationFrame (A ∘ f) (L ∘ f) (w ∘ f)
      hw hL k c hwt hk
  let g (x : X) : Orientation ℝ S (Fin m) :=
    Orientation.map (Fin m) (s x).symm.toLinearEquiv (o x)
  have hg : Continuous g := continuous_coordinates A Z e H hbase he f hf s hs hdim o ho
  let : DiscreteTopology (Orientation ℝ S (Fin m)) := ⟨rfl⟩
  let : DiscreteTopology (Orientation ℝ V (Fin n)) := ⟨rfl⟩
  have hmodel : Continuous (fun q : Orientation ℝ S (Fin m) =>
      splitInducedOrientation (Basis.singleton (Fin 1) ℝ) bV σ c.symm.toLinearEquiv q) :=
    continuous_of_discreteTopology
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply (hmodel.comp hg).congr
  intro x
  symm
  have hcoord := orientation_coordinates (A ∘ f) (L ∘ f) (w ∘ f)
    hw hL k c bV bK σ x (o x)
  exact (congrArg (Orientation.map (Fin n) (k x).symm.toLinearEquiv) hcoord).trans
    ((Orientation.map (Fin n) (k x).toLinearEquiv).symm_apply_apply _)

/-- A constant finite model splitting derived from the already supplied
index convention. It is auxiliary model algebra; the actual kernel frames
and whole-space witness remain unchanged. -/
def modelSplit {n m : ℕ} (hdim : finrank ℝ S = m)
    (bV : Basis (Fin n) ℝ V) (σ : Fin 1 ⊕ Fin n ≃ Fin m) : S ≃L[ℝ] ℝ × V := by
  let : FiniteDimensional ℝ V := bV.finiteDimensional_of_finite
  have hn : finrank ℝ V = n := by simpa using finrank_eq_card_basis bV
  have hm : 1 + n = m := by simpa using Fintype.card_congr σ
  exact ContinuousLinearEquiv.ofFinrankEq (by simpa [finrank_prod, hdim, hn] using hm.symm)

/-- No model splitting is a premise: finite-dimensional algebra produces it
from the same dimension convention, including an empty chart domain. -/
theorem locally_constant_from_frame
    (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
    (Z : VectorBundleCore ℝ B S ι) (e : ∀ b, S ≃L[ℝ] (A b).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b, v⟩).val.2 = (e b v : E))
    {n m : ℕ} (hdim : finrank ℝ S = m)
    (bV : Basis (Fin n) ℝ V)
    (f : X → B) (hf : Continuous f) (hwt : Continuous (w ∘ f))
    (hw : ∀ x, A (f x) (w (f x)) = 0) (hL : ∀ x, L (f x) (w (f x)) ≠ 0)
    (k : ∀ x, V ≃L[ℝ] ((A (f x)).prod (L (f x))).ker)
    (hk : Continuous (fun x =>
      ((A (f x)).prod (L (f x))).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (bK : ∀ x, Basis (Fin n) ℝ ((A (f x)).prod (L (f x))).ker)
    (σ : Fin 1 ⊕ Fin n ≃ Fin m)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin m))
    (ho : Continuous (alongSection A Z e hdim f o)) :
    IsLocallyConstant (fun x => Orientation.map (Fin n) (k x).symm.toLinearEquiv
      (OrbitPhaseOrientation.orientation (A (f x)) (L (f x)) (w (f x))
        (hw x) (hL x) (bK x) σ (o x))) := by
  exact locally_constant_along A L w Z e H hbase he hdim bV f hf hwt hw hL
    k hk (modelSplit hdim bV σ) bK σ o ho

/-- The actual phase-coordinate ray is locally constant after cancelling
the SAME positive orbit vector. The auxiliary bases may vary arbitrarily;
continuity is imposed on the genuine ambient phase frame. -/
theorem locally_constant
    (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
    (hw : ∀ b, A b (w b) = 0) (hL : ∀ b, L b (w b) ≠ 0)
    (Z : VectorBundleCore ℝ B S ι) (e : ∀ b, S ≃L[ℝ] (A b).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b, v⟩).val.2 = (e b v : E))
    {n m : ℕ} (hdim : finrank ℝ S = m)
    (bV : Basis (Fin n) ℝ V)
    (f : X → B) (hf : Continuous f) (hwt : Continuous (w ∘ f))
    (k : ∀ x, V ≃L[ℝ] ((A (f x)).prod (L (f x))).ker)
    (hk : Continuous (fun x =>
      ((A (f x)).prod (L (f x))).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (c : S ≃L[ℝ] ℝ × V)
    (bK : ∀ x, Basis (Fin n) ℝ ((A (f x)).prod (L (f x))).ker)
    (σ : Fin 1 ⊕ Fin n ≃ Fin m)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin m))
    (ho : Continuous (alongSection A Z e hdim f o)) :
    IsLocallyConstant (fun x => Orientation.map (Fin n) (k x).symm.toLinearEquiv
      (OrbitPhaseOrientation.orientation (A (f x)) (L (f x)) (w (f x))
        (hw (f x)) (hL (f x)) (bK x) σ (o x))) := by
  exact locally_constant_along A L w Z e H hbase he hdim bV f hf hwt
    (fun x => hw (f x)) (fun x => hL (f x)) k hk c bK σ o ho

end IndexTheory.FredholmOrientation.PhaseOrientationCoordinates

#lint- only unusedArguments simpNF checkType synTaut
