/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChildLeavesProof
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Geometry.Manifold.IsolatedPoints

/-! # Box 2.18, `R_X(a) = |t| R_{g_t}(p)`: the scaled transfer, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18(b), (c), l.762–765, used at
l.7655. `Box218ScalarScaledTransferStatement` (`Box218ChildLeavesProof.lean`, frozen) is
**proved** here (`box218ScalarScaledTransfer`), through three children, all proved:

* `Box218ScaledLocalIsometryScalarStatement` (generic, **proved**,
  `box218ScaledLocalIsometryScalar`):
  if `ψ : (C, g') → (R, g)` between manifolds of the same positive dimension satisfies, locally,
  `d_{g'} = √c · d_g ∘ (ψ × ψ)` with `c > 0`, then `R_{g'}(p) = c⁻¹ R_g(ψ p)` (local
  Myers–Steenrod for `c⁻¹ g'`, naturality of `R` under a partial diffeomorphism, scaling of `R`).
* `Box218RegularChartThroughStatement` (**proved**: `box218RegularChartThrough`): every
  `a ∈ ℛ_X` is seen, at every time `t`, by a regular chart `φ` at a chart time `s = t`:
  `φ_t(φ(p, s)) = ι a` (2.18(b) and the atlas covering `ℛ`).
* `Box218RegularChartDimStatement` (**proved**: `box218RegularChartDim`): a nonempty regular
  chart carrying a scaled local isometry into `ℛ_X` as in 2.18(c) has dimension `n`.

*Glue.* With `φ, s, p` from the second child and `ψ` from 2.18(c): `ι (ψ p) = ι a`, so `ψ p = a`
(`ι` is an open embedding); the third child gives `dim φ = n`; the first child with `c = |s|`
gives `R_{φ.metric s}(p) = |s|⁻¹ R_X(a)`, and `|s| > 0` since chart times are negative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

universe u v

/-! ## Children -/

/-- **Child (scaled local isometry and scalar curvature, generic).** Let `C`, `R` be smooth
manifolds of the same positive dimension `n` with metrics `g'`, `g`, let `c > 0`, and let
`ψ : C → R` satisfy, near every point, `d_{g'}(a, b) = √c · d_g(ψ a, ψ b)`. Then
`R_{g'}(p) = c⁻¹ R_g(ψ p)` for every `p`.
*Why true:* `d_{c⁻¹ g'} = d_g ∘ (ψ × ψ)` locally, so by local Myers–Steenrod `ψ` is a smooth local
diffeomorphism with `ψ^* g = c⁻¹ g'`; scalar curvature is natural under it and
`R_{c⁻¹ g'} = c R_{g'}`. -/
def Box218ScaledLocalIsometryScalarStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {C : Type u} {R : Type v} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
    [IsManifold (𝓡 n) ∞ R] [T2Space R] [SigmaCompactSpace R]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (c : ℝ)
    (_hc : 0 < c) (ψ : C → R), m = n →
    (∀ q, ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g (ψ a) (ψ b)) →
    ∀ p, metricScalarAt g' p = c⁻¹ * metricScalarAt g (ψ p)

/-- **Child (a regular chart through a regular point at a given time).** For every `a ∈ ℛ_X`
and every time `t` there is a chart `φ` of the regular atlas, a chart time `s = t` and a point
`p` with `φ_t(φ(p, s)) = ι a`.
*Why true:* `y := φ_t⁻¹(ι a)` is regular by 2.18(b); a chart of the atlas covers `(t, y)`, and
chart maps preserve time. -/
def Box218RegularChartThroughStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      ∀ (a : reg.R) (t : L.limit.times), ∃ φ ∈ L.regSpacetime.atlas, ∃ s : φ.times,
        (s : ℝ) = t ∧ ∃ p : φ.Carrier,
          Sm.phi (φ (p, s)).val.time (φ (p, s)).val.point = reg.ι a

/-- **Child (the regular charts have dimension `n`).** If a regular chart `φ`, at a chart time
`s`, carries a map `ψ : φ.Carrier → ℛ_X` with `ι ∘ ψ = φ_s ∘ φ(·, s)` that is locally a
`√|s|`-scaled isometry (2.18(c)), and `φ.Carrier` is nonempty, then `dim φ = n`.
*Why true:* the chart slice `φ(·, s)` is an open embedding into `𝒳_s` (`s` is a left accumulation
time; `RegularChart.isOpenEmbedding_slice_of_leftAccumulation`), `φ_s` is a homeomorphism onto `X`
and `ι` an open embedding, so `ψ` is an injective open map. Local Myers–Steenrod
(`finrank_le_of_riemannianEDistOf_eq`) for `ψ` (with `|s|⁻¹ g_s`) and for its inverse on the open
image gives both inequalities, if both dimensions are positive; a `0`-dimensional nonempty chart
would make a point of the `n`-manifold `ℛ_X` open (as in `Box216RegSliceVolumeTransfer`,
`volume_eq_image_of_lift`). -/
def Box218RegularChartDimStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∀ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) →
        (∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
        Nonempty φ.Carrier → φ.dim = n

/-! ## Proofs of the children -/

/-- **`Box218ScaledLocalIsometryScalarStatement`**: a locally `√c`-scaled isometry between
manifolds of the same positive dimension scales the scalar curvature by `c⁻¹`. -/
theorem box218ScaledLocalIsometryScalar : Box218ScaledLocalIsometryScalarStatement.{u, v} := by
  intro m n _ C R _ _ _ _ _ _ _ _ _ _ g' g c hc ψ hmn hloc p
  subst hmn
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne m⟩
  let g'' := scaleMetric c⁻¹ (inv_pos.mpr hc) g'
  have hsq : ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (inv_pos.mpr hc).le,
      inv_mul_cancel₀ hc.ne', Real.sqrt_one, ENNReal.ofReal_one]
  have hloc' : ∀ x ∈ (univ : Set C), ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W,
      riemannianEDistOf g (ψ a) (ψ b) = riemannianEDistOf g'' a b := fun x _ => by
    obtain ⟨U, hU, hd⟩ := hloc x
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    rw [edistOf_scale, hd a ha b hb, ← mul_assoc, hsq, one_mul]
  have hdiff := isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq g'' g rfl isOpen_univ hloc'
  obtain ⟨Φ, hpΦ, hEq⟩ := hdiff ⟨p, mem_univ p⟩
  have hlocΦ : ∀ x ∈ Φ.source, ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W,
      riemannianEDistOf g ((Φ : C → R) a) ((Φ : C → R) b) = riemannianEDistOf g'' a b := by
    intro x hx
    obtain ⟨W, hW, hd⟩ := hloc' x (mem_univ x)
    refine ⟨W ∩ Φ.source, inter_mem hW (Φ.open_source.mem_nhds hx), fun a ha b hb => ?_⟩
    rw [← hEq ha.2, ← hEq hb.2]
    exact hd a ha.1 b hb.1
  have hiso := (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq g'' g hlocΦ).2
  let U : TopologicalSpace.Opens C := ⟨Φ.source, Φ.open_source⟩
  have hmet : ∀ x : U, ∀ v w : TangentSpace (𝓡 m) x,
      (g''.restrictOpen U).inner x v w =
        g.inner (Φ x) (mfderiv (𝓡 m) (𝓡 m) (Φ : C → R) x v)
          (mfderiv (𝓡 m) (𝓡 m) (Φ : C → R) x w) := by
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    exact (hiso x x.2 v w).symm
  have he := CheegerGromovCompactness.metricScalarAt_eq_of_partialDiffeomorph_restriction Φ U
    le_rfl (g''.restrictOpen U) g hmet ⟨p, hpΦ⟩
  rw [CheegerGromovCompactness.metricScalarAt_restrictOpen] at he
  have hp : (Φ : C → R) p = ψ p := (hEq hpΦ).symm
  change metricScalarAt (scaleMetric c⁻¹ (inv_pos.mpr hc) g') p = _ at he
  rw [metricScalarAt_scaleMetric, inv_inv, hp] at he
  rw [← he]
  field_simp

/-- **`Box218RegularChartThroughStatement`**: a regular chart through `φ_t⁻¹(ι a)` at time `t`. -/
theorem box218RegularChartThrough : Box218RegularChartThroughStatement := by
  intro n _ Y₀ τ₀ Tinf L hI X _ _ _ Sm reg hiff a t
  have hreg : (⟨t, Sm.phiInv t (reg.ι a)⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart :=
    (hiff t _).2 ⟨a, (Sm.phi_phiInv t _).symm⟩
  obtain ⟨φ, hφ, ⟨p, s⟩, hps⟩ := L.regSpacetime.exists_mem_range ⟨_, hreg⟩
  have hst : (s : ℝ) = t := by
    have h := φ.time_apply (p, s)
    rw [hps] at h
    exact h.symm
  refine ⟨φ, hφ, s, hst, p, ?_⟩
  rw [hps]
  exact Sm.phi_phiInv t _

/-- A lift `ψ : C → R` of an open embedding `θ : C → X` through an open embedding `ι : R → X`,
locally distance-preserving, from a nonempty manifold into a manifold of positive dimension `n`:
then `dim C = n` (as in `Box216RegSliceVolumeTransfer`). -/
theorem box218_dim_eq_of_lift {m n : ℕ} {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] {R : Type*} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) R] [IsManifold (𝓡 n) ∞ R] [T2Space R]
    [SigmaCompactSpace R] {X : Type*} [TopologicalSpace X]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (hn : n ≠ 0)
    {θ : C → X} (hθ : IsOpenEmbedding θ) {ι : R → X} (hι : IsOpenEmbedding ι) {ψ : C → R}
    (hψ : ∀ y, ι (ψ y) = θ y)
    (hloc : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = riemannianEDistOf g (ψ a) (ψ b))
    (hC : Nonempty C) : m = n := by
  have hinj : Function.Injective ψ := fun a b h => hθ.injective (by rw [← hψ, ← hψ, h])
  have himg : ∀ W, ψ '' W = ι ⁻¹' (θ '' W) := by
    intro W
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (hψ w).symm⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, hι.injective ((hψ w).trans hx)⟩
  have hψo : IsOpenMap ψ := fun W hW =>
    (himg W) ▸ (hθ.isOpenMap W hW).preimage hι.continuous
  by_cases hm : m = 0
  · have a : C := hC.some
    have h := hψo _ (isOpen_singleton_of_eq_zero (X := C) hm a)
    rw [image_singleton] at h
    exact absurd h (not_isOpen_singleton_of_ne_zero (X := R) hn (ψ a))
  · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hm⟩
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
    have a : C := hC.some
    obtain ⟨U, hU, hd⟩ := hloc a
    have h1 := finrank_le_of_riemannianEDistOf_eq g' g hU
      (fun x hx y hy => (hd x hx y hy).symm)
    classical
    let χ : R → C := Function.invFun ψ
    have hχ : ∀ y, χ (ψ y) = y := Function.leftInverse_invFun hinj
    have hU' : ψ '' interior U ∈ 𝓝 (ψ a) :=
      (hψo _ isOpen_interior).mem_nhds ⟨a, mem_interior_iff_mem_nhds.2 hU, rfl⟩
    have h2 := finrank_le_of_riemannianEDistOf_eq g g' (f := χ) hU' (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hχ, hχ]
      exact hd x (interior_subset hx) y (interior_subset hy))
    simp only [finrank_euclideanSpace_fin] at h1 h2
    omega

/-- **`Box218RegularChartDimStatement`**: a nonempty regular chart with a scaled local isometry
into `ℛ_X` as in 2.18(c) has dimension `n`. -/
theorem box218RegularChartDim : Box218RegularChartDimStatement := by
  intro n _ Y₀ τ₀ Tinf L hI X _ _ _ Sm reg φ hφ s ψ hψι hψloc hne
  change φ ∈ range RegularChart.toRegularPartChart at hφ
  obtain ⟨c, rfl⟩ := hφ
  have hsI : (s : ℝ) ∈ L.limit.times := c.times_subset s.2.1
  have hsneg : (s : ℝ) < 0 := ((Set.ext_iff.mp L.times_eq _).mp hsI).1
  have hIl : ∀ r ∈ L.limit.times, ∃ r' ∈ L.limit.times, r' < r := by
    intro r hr
    obtain ⟨r', hr', hlt⟩ := limitTimes_leftOpen Tinf r (L.limit.subset hr)
    exact ⟨r', L.fullyDefined hr', hlt⟩
  have hacc : IsLeftAccumulationTime L.limit.times (s : ℝ) :=
    isLeftAccumulationTime_of_leftOpen L.ordConnected hIl hsI
  let st : L.limit.times := ⟨s, hsI⟩
  have : NeZero (solitonScale st) := ⟨(solitonScale_pos hsneg).ne'⟩
  let θ : c.Carrier → X := fun y => Sm.phi st (c.slice ⟨s, s.2.1⟩ y)
  have hθ : IsOpenEmbedding θ :=
    ((ScaledMetric.homeomorph (solitonScale st) X).symm.isOpenEmbedding.comp
      (Sm.slice st).toHomeomorph.isOpenEmbedding).comp
      (c.isOpenEmbedding_slice_of_leftAccumulation ⟨s, s.2.1⟩ hacc)
  have hψθ : ∀ y, reg.ι (ψ y) = θ y := fun y => hψι y
  have hc : 0 < |(s : ℝ)|⁻¹ := inv_pos.mpr (abs_pos.mpr hsneg.ne)
  have hsq : ENNReal.ofReal (Real.sqrt |(s : ℝ)|⁻¹) * ENNReal.ofReal (Real.sqrt |(s : ℝ)|) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hc.le,
      inv_mul_cancel₀ (abs_pos.mpr hsneg.ne).ne', Real.sqrt_one, ENNReal.ofReal_one]
  change c.dim = n
  refine box218_dim_eq_of_lift (scaleMetric _ hc (c.metric s)) reg.g (NeZero.ne n) hθ
    reg.singular.isOpenEmbedding hψθ (fun p => ?_) hne
  obtain ⟨U, hU, hd⟩ := hψloc p
  refine ⟨U, hU, fun a ha b hb => ?_⟩
  rw [edistOf_scale]
  calc ENNReal.ofReal (Real.sqrt |(s : ℝ)|⁻¹) * riemannianEDistOf (c.metric s) a b
      = ENNReal.ofReal (Real.sqrt |(s : ℝ)|⁻¹) *
          (ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) :=
        congrArg _ (hd a ha b hb)
    _ = riemannianEDistOf reg.g (ψ a) (ψ b) := by rw [← mul_assoc, hsq, one_mul]

/-! ## The glue -/

/-- **`Box218ScalarScaledTransferStatement`** (`R_X(a) = |t| R_{g_t}(p)`) over the chart
dimension child (the other two children are used through their proofs). -/
theorem box218ScalarScaledTransfer_of_children (hdim : Box218RegularChartDimStatement) :
    Box218ScalarScaledTransferStatement := by
  intro n _ Y₀ τ₀ Tinf L hI X _ _ _ Sm reg hiff hmet a t
  obtain ⟨φ, hφ, s, hs, p, hp⟩ := box218RegularChartThrough L hI X Sm reg hiff a t
  obtain ⟨ψ, hψι, hψloc⟩ := hmet φ hφ s
  have hdn : φ.dim = n := hdim L hI X Sm reg φ hφ s ψ hψι hψloc ⟨p⟩
  have hψp : ψ p = a := reg.singular.isOpenEmbedding.injective ((hψι p).trans hp)
  have hsneg : (s : ℝ) < 0 := by
    exact ((Set.ext_iff.mp L.times_eq _).mp (φ.times_subset s.2)).1
  have hc : 0 < |(s : ℝ)| := abs_pos.mpr hsneg.ne
  have key := box218ScaledLocalIsometryScalar (φ.metric s) reg.g |(s : ℝ)| hc ψ hdn hψloc p
  refine ⟨φ, hφ, s, hs, p, ?_⟩
  rw [key, hψp, ← hs, metricScalar_eq_scal]
  field_simp

/-- **`Box218ScalarScaledTransferStatement`** (`R_X(a) = |t| R_{g_t}(p)`), unconditionally. -/
theorem box218ScalarScaledTransfer : Box218ScalarScaledTransferStatement :=
  box218ScalarScaledTransfer_of_children box218RegularChartDim

end RicciFlow.Bamler.Structure
