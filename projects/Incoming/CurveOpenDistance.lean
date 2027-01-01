/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the terminal completions on a curve.
-/
import CurveRetained

/-! # The distance on the specified open

Both marked metrics are limits of one and the same family of heat gaps.
This gives an isometry extending inclusion and the time supremum on
the completion of the prescribed open itself.
-/

noncomputable section
open Set Filter UniformSpace AlgebraicGeometry Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {L : Type*} [MetricSpace L]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y]
    {X : Scheme.{0}} {N : Type*} [TopologicalSpace N]

local notation "II" => 𝓘(ℝ, F)

/-- Use the terminal metric restricted to the inverse image of the
given open. The isometry commutes with both markings. -/
def CurveOpenDistance (m : Y → X) (q : Y → N)
    (h : SmoothRiemannianMetric II Y) (T : ℝ) (G : ℝ → N → N → ℝ) (ι : Y → L) : Prop :=
  ∀ e : L ≃ₜ N, (∀ y : Y, e (ι y) = q y) →
    ∀ O : X.Opens, Nonempty O → ∃ Ω : TopologicalSpace.Opens Y,
    (∀ y, y ∈ Ω ↔ m y ∈ O) ∧
    ∃ _ : ConnectedSpace Ω,
    let : LocallyCompactSpace Ω := Manifold.locallyCompact_of_finiteDimensional II
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    let : PseudoMetricSpace Ω := (h.restrictOpen Ω).toPseudoMetricSpace
    ∃ b : Completion Ω ≃ₜ N, (∀ y : Ω, b y = q y.val) ∧
      (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (b.symm y) (b.symm z))) ∧
      ∃ i : Completion Ω ≃ᵢ L,
        (∀ y : Ω, i y = ι y.val) ∧ (∀ v, e (i v) = b v) ∧
        ∀ j : Completion Ω ≃ᵢ L, (∀ y : Ω, j y = ι y.val) → j = i

/-- Transfer the supremum to every retained open without changing
the row measures or the metric on any proper slice. -/
theorem curve_open_distance {m : Y → X} {q : Y → N} {h : SmoothRiemannianMetric II Y}
    {T : ℝ} {G : ℝ → N → N → ℝ} (hr : CurveRetained m q h T G)
    (ι : Y → L) (hd : DenseRange ι) :
    ∀ a : L ≃ₜ N, (∀ y : Y, a (ι y) = q y) →
    ((fun y z => dist (a.symm y) (a.symm z)) =
      (fun y z => limUnder (𝓝[<] T) (fun s => G s y z))) →
    (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (a.symm y) (a.symm z))) →
    CurveOpenDistance m q h T G ι := by
  intro a ha hlim hlub e he O hO
  have : T2Space N := a.t2Space
  have heq : ⇑e = a := hd.equalizer e.continuous a.continuous
    (funext fun y => (he y).trans (ha y).symm)
  have ea : e = a := Homeomorph.ext (congrFun heq)
  subst e
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional II
  obtain ⟨Ω, hΩ, hcon, _, _, hm⟩ := hr O hO
  refine ⟨Ω, hΩ, hcon, ?_⟩
  intro _
  let : LocallyCompactSpace Ω := Manifold.locallyCompact_of_finiteDimensional II
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  let : PseudoMetricSpace Ω := (h.restrictOpen Ω).toPseudoMetricSpace
  intro _
  obtain ⟨b, hb, _, _, hbD, _⟩ := hm
  have hedist (y z : N) : dist (a.symm y) (a.symm z) = dist (b.symm y) (b.symm z) :=
    congrFun (congrFun (hlim.trans hbD.symm) y) z
  refine ⟨b, hb, fun y z => (hedist y z) ▸ hlub y z, ?_⟩
  let k := b.trans a.symm
  have hi : Isometry k := by
    apply isometry_iff_dist_eq.mpr
    intro u v
    change dist (a.symm (b u)) (a.symm (b v)) = _
    rw [hedist, b.symm_apply_apply, b.symm_apply_apply]
  let i : Completion Ω ≃ᵢ L := ⟨k.toEquiv, hi⟩
  have hk (v : Completion Ω) : a (i v) = b v := a.apply_symm_apply (b v)
  have hinc (y : Ω) : i y = ι y.val := by
    apply a.injective
    rw [hk, hb, ha]
    rfl
  refine ⟨i, hinc, hk, ?_⟩
  intro j hj
  have eij : ⇑j = i := Completion.denseRange_coe.equalizer j.continuous i.continuous
    (funext fun y => (hj y).trans (hinc y).symm)
  exact IsometryEquiv.ext (congrFun eij)

end MMPCheck.Projective
end
