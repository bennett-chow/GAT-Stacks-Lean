/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanZero
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# Density of actual smooth coefficient-mean-zero forms

Smooth forms with zero actual coefficient integrals embed densely and
injectively into the closed mean-zero covariant H1 space.

The proof constructs a continuous finite-dimensional correction with smooth
image. The coefficient-integral image of the smooth core is closed because it
is finite-dimensional, and it contains the image of the full completion by
density. An algebraic right inverse into smooth forms, composed with the actual
H1 embedding, is continuous on this finite-dimensional range. Subtracting the
resulting correction projects onto the kernel and preserves smooth forms.

This proves density in the kernel subtype, not ambient density of a proper
kernel. No scalar gap, connection, torsion bound, or boundaryless assumption
is needed. The correction is used only to establish density; it is not claimed
to be averaging in a parallel frame or an orthogonal projection.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
section KernelDensity
variable {A V W : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
private theorem dense_kernel_restriction (i : A →ₗ[ℝ] V) (hi : DenseRange i) (Q : V →L[ℝ] W) :
    Dense {v : Q.ker | (v : V) ∈ Set.range i} := by
  let f : A →ₗ[ℝ] W := Q.toLinearMap.comp i
  have hf : ∀ v : V, Q v ∈ LinearMap.range f := by
    intro v
    refine hi.induction ?_ ((LinearMap.range f).closed_of_finiteDimensional.preimage Q.continuous) v
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let j : LinearMap.range f →L[ℝ] V := (i.comp r).toContinuousLinearMap
  let q : V →L[ℝ] LinearMap.range f := Q.codRestrict (LinearMap.range f) hf
  have hj (w : LinearMap.range f) : Q (j w) = w :=
    congrArg Subtype.val (LinearMap.congr_fun hr w)
  let p : V →L[ℝ] Q.ker := (ContinuousLinearMap.id ℝ V - j.comp q).codRestrict Q.ker (by
    intro v
    change Q (v - j (q v)) = 0
    rw [map_sub, hj]
    exact sub_self _)
  have hp (v : Q.ker) : p v = v := by
    apply Subtype.ext
    change (v : V) - j (q v) = v
    have hz : q v = 0 := by
      apply Subtype.ext
      exact v.property
    rw [hz, map_zero, sub_zero]
  have hps : Function.Surjective p := fun v => ⟨v, hp v⟩
  have hpi : DenseRange (p ∘ i) := hps.denseRange.comp hi p.continuous
  apply hpi.mono
  rintro _ ⟨a, rfl⟩
  refine ⟨a - r (q (i a)), ?_⟩
  change i (a - r (q (i a))) = i a - j (q (i a))
  rw [map_sub]
  rfl

end KernelDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Actual smooth forms whose embedded coefficient means vanish. -/
def smoothMeanZeroFrameForms (k : ℕ) : Submodule ℝ (DifferentialForm I M k) :=
  (meanZeroFrameH1 g X hframe horth k).comap (toFrameH1 g X k)

/-- The smooth subspace is exactly the usual coefficientwise zero-integral space. -/
theorem mem_smoothMeanZeroFrameForms_iff {k : ℕ} (α : DifferentialForm I M k) :
    α ∈ smoothMeanZeroFrameForms g X hframe horth k ↔
      ∀ v : Fin k → ι, integralSmooth g (formCoefficient X α v) = 0 :=
  toFrameH1_mem_meanZeroFrameH1_iff g X hframe horth α

/-- Canonical embedding of actual smooth mean-zero forms into mean-zero H1. -/
def toMeanZeroFrameH1 (k : ℕ) :
    smoothMeanZeroFrameForms g X hframe horth k →ₗ[ℝ] meanZeroFrameH1 g X hframe horth k :=
  ((toFrameH1 g X k).domRestrict (smoothMeanZeroFrameForms g X hframe horth k)).codRestrict
    (meanZeroFrameH1 g X hframe horth k) (fun α => α.property)

/-- The embedding retains the actual full H1 value of the smooth form. -/
theorem toMeanZeroFrameH1_coe {k : ℕ} (α : smoothMeanZeroFrameForms g X hframe horth k) :
    (toMeanZeroFrameH1 g X hframe horth k α : FrameH1 g X k) = toFrameH1 g X k α := rfl

/-- Actual smooth mean-zero forms are dense in the completed mean-zero space. -/
theorem toMeanZeroFrameH1_denseRange (k : ℕ) :
    DenseRange (toMeanZeroFrameH1 g X hframe horth k) := by
  let Q := (coefficientIntegralsL2 g X hframe horth k).comp (FrameH1.value g X k)
  have h := dense_kernel_restriction (toFrameH1 g X k) (toFrameH1_denseRange g X k) Q
  apply h.mono
  rintro u ⟨α, hα⟩
  refine ⟨⟨α, ?_⟩, ?_⟩
  · change toFrameH1 g X k α ∈ meanZeroFrameH1 g X hframe horth k
    rw [hα]
    exact u.property
  · apply Subtype.ext
    exact hα

/-- The actual smooth mean-zero embedding is faithful. -/
theorem toMeanZeroFrameH1_injective (k : ℕ) :
    Function.Injective (toMeanZeroFrameH1 g X hframe horth k) := by
  intro α β h
  apply Subtype.ext
  apply toFrameH1_injective g X k
  exact congrArg (fun u : meanZeroFrameH1 g X hframe horth k => (u : FrameH1 g X k)) h

end DifferentialGeometry.Geometry.Hodge.Frame
