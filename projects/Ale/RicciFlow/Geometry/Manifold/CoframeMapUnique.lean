/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoframeUnique
import RicciFlow.Geometry.Manifold.CoframeVectorField

/-! # Uniqueness for coframe-preserving maps into an actual manifold

Local realization charts reduce the differential equation to the proved
Euclidean uniqueness theorem. No group structure is imposed on the target.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]
  (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
  (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
  (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
  (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
  (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
  (hc : ∀ i, ∀ y ∈ (c i).source,
    (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) = omega y)

include hcover htheta hinverse hc

set_option backward.isDefEq.respectTransparency false in
/-- Maps pulling the actual target coframe back to the same continuous
source form agree near a common value. The target coframe has actual smooth
invertible realizations in a covering family of charts. -/
theorem eventuallyEq_of_common_manifold_pullback
    (alpha : P → P →L[ℝ] E) {U : Set P} (hU : IsOpen U)
    (halpha : ContinuousOn alpha U) {f g : P → M}
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U)
    (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hdf : ∀ x ∈ U, (omega (f x)).comp (mfderiv 𝓘(ℝ, P) I f x) = alpha x)
    (hdg : ∀ x ∈ U, (omega (g x)).comp (mfderiv 𝓘(ℝ, P) I g x) = alpha x)
    {p : P} (hp : p ∈ U) (hbase : f p = g p) : f =ᶠ[𝓝 p] g := by
  obtain ⟨i, hi⟩ := hcover (f p)
  let V := (U ∩ f ⁻¹' (c i).source) ∩ g ⁻¹' (c i).source
  have hV₀ : IsOpen (U ∩ f ⁻¹' (c i).source) :=
    hf.continuousOn.isOpen_inter_preimage hU (c i).open_source
  have hV : IsOpen V := (hg.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    hV₀ (c i).open_source
  have hpV : p ∈ V := ⟨⟨hp, hi⟩, by change g p ∈ (c i).source; rw [← hbase]; exact hi⟩
  have hcf : DifferentiableOn ℝ ((c i) ∘ f) V := by
    apply mdifferentiableOn_iff_differentiableOn.mp
    exact (c i).contMDiffOn.mdifferentiableOn (by simp) |>.comp
      (hf.mono fun _ hx => hx.1.1) (fun _ hx => hx.1.2)
  have hcg : DifferentiableOn ℝ ((c i) ∘ g) V := by
    apply mdifferentiableOn_iff_differentiableOn.mp
    exact (c i).contMDiffOn.mdifferentiableOn (by simp) |>.comp
      (hg.mono fun _ hx => hx.1.1) (fun _ hx => hx.2)
  have hpull {k : P → M} (hk : MDifferentiableOn 𝓘(ℝ, P) I k U)
      (hdk : ∀ x ∈ U, (omega (k x)).comp (mfderiv 𝓘(ℝ, P) I k x) = alpha x)
      (x : P) (hx : x ∈ U) (hkx : k x ∈ (c i).source) :
      (theta ((c i) (k x))).comp (fderiv ℝ ((c i) ∘ k) x) = alpha x := by
    have hd := mfderiv_comp x
      (((c i).contMDiffOn.contMDiffAt ((c i).open_source.mem_nhds hkx)).mdifferentiableAt
        (by simp)) ((hk x hx).mdifferentiableAt (hU.mem_nhds hx))
    have hd' : fderiv ℝ ((c i) ∘ k) x =
        (mfderiv I 𝓘(ℝ, Q) (c i) (k x)).comp (mfderiv 𝓘(ℝ, P) I k x) := by
      simpa only [mfderiv_eq_fderiv] using! hd
    rw [hd', ← ContinuousLinearMap.comp_assoc, hc i (k x) hkx, hdk x hx]
  have he := eventuallyEq_of_common_pullback theta htheta alpha hV
    (halpha.mono fun _ hx => hx.1.1) hcf hcg
    (fun x hx => hpull hf hdf x hx.1.1 hx.1.2)
    (fun x hx => hpull hg hdg x hx.1.1 hx.2)
    hpV (congrArg (c i) hbase) (hinverse i _ ((c i).toPartialEquiv.map_source hi))
  filter_upwards [he, hV.mem_nhds hpV] with x hx hVx
  exact (c i).toPartialEquiv.injOn hVx.1.2 hVx.2 hx

/-- Two actual maps pulling back the same continuous form agree on an open
connected source if they agree at one point. -/
theorem eqOn_of_common_manifold_pullback [T2Space M]
    (alpha : P → P →L[ℝ] E) {U : Set P} (hU : IsOpen U)
    (hconn : IsPreconnected U) (halpha : ContinuousOn alpha U) {f g : P → M}
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U)
    (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hdf : ∀ x ∈ U, (omega (f x)).comp (mfderiv 𝓘(ℝ, P) I f x) = alpha x)
    (hdg : ∀ x ∈ U, (omega (g x)).comp (mfderiv 𝓘(ℝ, P) I g x) = alpha x)
    {p : P} (hp : p ∈ U) (hbase : f p = g p) : EqOn f g U := by
  let : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  have hclosed : IsClosed {x : U | f x = g x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
  have hopen : IsOpen {x : U | f x = g x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact continuous_subtype_val.continuousAt
      (eventuallyEq_of_common_manifold_pullback c hcover theta htheta omega hinverse hc
        alpha hU halpha hf hg hdf hdg x.property hx)
  have he : {x : U | f x = g x} = univ :=
    (show IsClopen {x : U | f x = g x} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨p, hp⟩, hbase⟩
  intro x hx
  have hm : (⟨x, hx⟩ : U) ∈ {x : U | f x = g x} := by rw [he]; trivial
  exact hm

end LocalCoframe
