/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.ManifoldRetraction
import HarmonicMaps.MeasureTheory.RectangleIntegral
import HarmonicMaps.Geometry.Riemannian.IsometricACVariation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Composition
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import HarmonicMaps.Geometry.Riemannian.ShortGeodesic
import HarmonicMaps.Geometry.Riemannian.IsometricScalarExtension
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousExtension
import HarmonicMaps.Analysis.Sobolev.RectangleInterpolation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import HarmonicMaps.Analysis.Calculus.CollaredTimeProfile
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual target-valued AC rectangles and intrinsic energy

One construction retains the literal canonical interpolant, its four edges and
actual weak derivatives. An AC time coordinate is constructed directly, including
constant padding. The compact extension, coordinate transport, membership and
packed differential calculations remain private. The affine and collared public
energy theorems specialize one profile construction. The numerical criterion
requires preconnectedness. Higher-dimensional filling and trace pasting remain
separate.
-/

section
noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Topology ENNReal

namespace DeGiorgi

private theorem exists_coordinatePermutationWitness {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hf : MemW1pWitness 2 f Ω) (σ : Equiv.Perm (Fin d)) :
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    ∃ hw : MemW1pWitness 2 (fun x => f (e x)) (e ⁻¹' Ω),
      ∀ x i, hw.weakGrad x i = hf.weakGrad (e x) (σ i) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have he := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding Ω
  let hw : MemW1pWitness 2 (fun x => f (e x)) (e ⁻¹' Ω) :=
    { memLp := hf.memLp.comp_measurePreserving he
      weakGrad := fun x => WithLp.toLp 2 (fun i => hf.weakGrad (e x) (σ i))
      weakGrad_component_memLp := fun i =>
        (hf.weakGrad_component_memLp (σ i)).comp_measurePreserving he
      isWeakGrad := by
        intro i
        change HasWeakPartialDeriv i ((fun y => hf.weakGrad y (σ i)) ∘ e)
          (f ∘ e) (e ⁻¹' Ω)
        apply hasWeakPartialDeriv_comp_continuousLinearEquiv e.toContinuousLinearEquiv
          e.measurePreserving i
        intro φ hφ hφc hφs
        have he_single : e.toContinuousLinearEquiv (EuclideanSpace.single i 1) =
            EuclideanSpace.single (σ i) 1 := by
          change e (EuclideanSpace.single i 1) = _
          exact EuclideanSpace.piLpCongrLeft_single σ i 1
        rw [he_single]
        exact hf.isWeakGrad (σ i) φ hφ hφc hφs }
  exact ⟨hw, fun _ _ => rfl⟩

private theorem deriv_scalar_into_one_coordinate (β : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (β s)) t =
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (deriv β t) := by
  let e := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  by_cases ht : DifferentiableAt ℝ β t
  · exact (e.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  · have hvec : ¬DifferentiableAt ℝ (e ∘ β) t := by
      intro hd
      exact ht (e.comp_differentiableAt_iff.mp hd)
    change deriv (e ∘ β) t = e (deriv β t)
    rw [deriv_zero_of_not_differentiableAt hvec,
      deriv_zero_of_not_differentiableAt ht, map_zero]

/-- A scalar AC profile supplies its own weak derivative in the time
coordinate of a finite rectangle. Both displayed stored derivatives are
literal identities, including at the exceptional points of the AC profile. -/
private theorem exists_ac_rectangle_time_coordinate_witness
    {β : ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hβ : AbsolutelyContinuousOnInterval β a b)
    (hdβ : MemLp (deriv β) 2 (volume.restrict (Icc a b))) :
    ∃ hβQ : MemW1pWitness 2 (fun x : EuclideanSpace ℝ (Fin 2) => β (x 0))
      {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d},
      ∀ x, hβQ.weakGrad x 0 = deriv β (x 0) ∧ hβQ.weakGrad x 1 = 0 := by
  let e := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  let βv : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => e (β t)
  have hβv : AbsolutelyContinuousOnInterval βv a b :=
    e.lipschitzWith.comp_absolutelyContinuousOnInterval hβ
  have hdβv : MemLp (deriv βv) 2 (volume.restrict (Icc a b)) := by
    have heq : deriv βv = fun t => e (deriv β t) :=
      funext (deriv_scalar_into_one_coordinate β)
    rw [heq]
    exact hdβ.continuousLinearMap_comp e.toContinuousLinearMap
  let hf := (MemW1pWitness.ofAbsolutelyContinuousComponent hab hβv hdβv
    (0 : Fin 1)).constantAxialExtension c d
  let σ := Equiv.swap (0 : Fin 2) 1
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hP0 (x : EuclideanSpace ℝ (Fin 2)) : P x 0 = x 1 := by
    simp [P, σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hP1 (x : EuclideanSpace ℝ (Fin 2)) : P x 1 = x 0 := by
    simp [P, σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  obtain ⟨hp, hpgrad⟩ := exists_coordinatePermutationWitness hf σ
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      hp.weakGrad x 0 = deriv β (x 0) ∧ hp.weakGrad x 1 = 0 := by
    constructor
    · rw [hpgrad x 0]
      change hf.weakGrad (P x) (σ 0) = deriv β (x 0)
      simp only [σ, Equiv.swap_apply_left]
      change deriv βv ((P x) 1) 0 = deriv β (x 0)
      rw [hP1 x, deriv_scalar_into_one_coordinate]
      rfl
    · rw [hpgrad x 1]
      change hf.weakGrad (P x) (σ 1) = 0
      simp only [σ, Equiv.swap_apply_right]
      rfl
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) => βv ((P x) 1) 0) =
      (fun x => β (x 0)) := by
    funext x
    rw [hP1 x]
    rfl
  have hdom : P ⁻¹' {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b} =
      {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hP0, hP1, and_comm]
  have hresult : ∃ hp' : MemW1pWitness 2
      (fun x : EuclideanSpace ℝ (Fin 2) => βv ((P x) 1) 0)
      (P ⁻¹' {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b}),
      ∀ x, hp'.weakGrad x 0 = deriv β (x 0) ∧ hp'.weakGrad x 1 = 0 :=
    ⟨hp, hgrad⟩
  have transport (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (S T : Set (EuclideanSpace ℝ (Fin 2))) (hfg : f = g) (hST : S = T) :
      (∃ hw : MemW1pWitness 2 f S,
        ∀ x, hw.weakGrad x 0 = deriv β (x 0) ∧ hw.weakGrad x 1 = 0) →
      (∃ hw : MemW1pWitness 2 g T,
        ∀ x, hw.weakGrad x 0 = deriv β (x 0) ∧ hw.weakGrad x 1 = 0) := by
    cases hfg
    cases hST
    exact id
  exact transport _ _ _ _ hfun hdom hresult

end DeGiorgi

end
end


section
section
noncomputable section
open Bundle Filter Function Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : N → Type _)]
variable [PseudoEMetricSpace N] [IsRiemannianManifold I N] [CompleteSpace N]
variable [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)]

/-- Construct an ambient compact smooth extension of the SAME canonical
short-geodesic map near the compact packed image of two actual continuous
curves. The returned neighborhood equality, rather than equality only on the
image, is available for the later weak chain rule. The target need not be
connected: the strict pair-window condition gives the relevant finite
intrinsic distances. The global ambient derivative bound may depend on the
embedding and this compact image. -/
private theorem IsRiemannianIsometricImmersion.exists_compact_shortGeodesic_extension
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hclose : ∀ s ∈ Icc a b, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ) :
    let pack : ℝ × ℝ → EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun z =>
      WithLp.toLp 2 (Sum.elim (fun _ : Unit => z.1)
        (Sum.elim (fun j => e (U z.2) j) (fun j => e (V z.2) j)))
    let C := pack '' (Icc (0 : ℝ) 1 ×ˢ Icc a b)
    C.Nonempty ∧ IsCompact C ∧
      ∃ (r : EuclideanSpace ℝ (Fin n) → N) (O : Set (EuclideanSpace ℝ (Fin n)))
        (T : EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) → EuclideanSpace ℝ (Fin n))
        (B : ℝ),
        IsOpen O ∧ range e ⊆ O ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r O ∧
        LeftInverse r e ∧ ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
        T =ᶠ[𝓝ˢ C] (fun z => e (shortGeodesic g hEnorm
          (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))))
          (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))))
          (z (Sum.inl ())))) ∧
        0 ≤ B ∧ (∀ z, ‖fderiv ℝ T z‖ ≤ B) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
          T (pack (t, s)) = e (shortGeodesic g hEnorm (U s) (V s) t) := by
  classical
  let : Nonempty N := ⟨U a⟩
  let P := EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n))
  let F := EuclideanSpace ℝ (Fin n)
  let pack : ℝ × ℝ → P := fun z =>
    WithLp.toLp 2 (Sum.elim (fun _ : Unit => z.1)
      (Sum.elim (fun j => e (U z.2) j) (fun j => e (V z.2) j)))
  let C : Set P := pack '' (Icc (0 : ℝ) 1 ×ˢ Icc a b)
  change C.Nonempty ∧ IsCompact C ∧ _
  have hpack : ContinuousOn pack (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Unit ⊕ (Fin n ⊕ Fin n) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    rcases i with u | j
    · exact continuous_fst.continuousOn
    · rcases j with j | j
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp he.continuous).comp_continuousOn
          (hU.comp continuous_snd.continuousOn (fun _ hx => hx.2))
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp he.continuous).comp_continuousOn
          (hV.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hpack
  have hCne : C.Nonempty := by
    refine ⟨pack (0, a), mem_image_of_mem pack ?_⟩
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hab⟩⟩
  obtain ⟨r, O, hO, heO, hr, hleft⟩ :=
    exists_smooth_neighborhood_retraction he.contMDiff hemb
      (he.isImmersion.mfderiv_injective (by simp))
  let τ : P → ℝ := fun z => z (Sum.inl ())
  let L : P → F := fun z => WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))
  let R : P → F := fun z => WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))
  have hτ : ContDiff ℝ ∞ τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl () : Unit ⊕ (Fin n ⊕ Fin n))).contDiff
  have hL : ContDiff ℝ ∞ L := by
    apply (contDiff_piLp 2).mpr
    intro j
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inr (Sum.inl j) : Unit ⊕ (Fin n ⊕ Fin n))).contDiff
  have hR : ContDiff ℝ ∞ R := by
    apply (contDiff_piLp 2).mpr
    intro j
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inr (Sum.inr j) : Unit ⊕ (Fin n ⊕ Fin n))).contDiff
  have hLp (t s : ℝ) : L (pack (t, s)) = e (U s) := by ext j; rfl
  have hRp (t s : ℝ) : R (pack (t, s)) = e (V s) := by ext j; rfl
  have hτp (t s : ℝ) : τ (pack (t, s)) = t := rfl
  let W : Set P := L ⁻¹' O ∩ R ⁻¹' O
  have hW : IsOpen W := (hO.preimage hL.continuous).inter (hO.preimage hR.continuous)
  have hrl : ContMDiffOn 𝓘(ℝ, P) I ∞ (r ∘ L) W :=
    hr.comp hL.contMDiff.contMDiffOn (fun _ hx => hx.1)
  have hrr : ContMDiffOn 𝓘(ℝ, P) I ∞ (r ∘ R) W :=
    hr.comp hR.contMDiff.contMDiffOn (fun _ hx => hx.2)
  let pair : P → N × N := fun z => (r (L z), r (R z))
  have hpair : ContMDiffOn 𝓘(ℝ, P) (I.prod I) ∞ pair W := hrl.prodMk hrr
  let D : Set (N × N) := {p | riemannianEDist I p.1 p.2 < ENNReal.ofReal ρ}
  have hD : IsOpen D := by
    let : PseudoEMetricSpace N := .ofRiemannianMetric I N
    change IsOpen {p : N × N | edist p.1 p.2 < ENNReal.ofReal ρ}
    exact isOpen_lt (continuous_fst.edist continuous_snd) continuous_const
  let Wρ : Set P := W ∩ pair ⁻¹' D
  have hWρ : IsOpen Wρ := hpair.continuousOn.isOpen_inter_preimage hW hD
  have hCW : C ⊆ Wρ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change L (pack (t, s)) ∈ O
      rw [hLp]
      exact heO (mem_range_self (U s))
    · change R (pack (t, s)) ∈ O
      rw [hRp]
      exact heO (mem_range_self (V s))
    · change riemannianEDist I (r (L (pack (t, s))))
        (r (R (pack (t, s)))) < ENNReal.ofReal ρ
      rw [hLp, hRp, hleft, hleft]
      exact hclose s hs
  let A : P → F := fun z =>
    e (shortGeodesic g hEnorm (r (L z)) (r (R z)) (τ z))
  have htuple : ContMDiffOn 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun z => (τ z, pair z)) Wρ :=
    hτ.contMDiff.contMDiffOn.prodMk (hpair.mono inter_subset_left)
  have hA : ContDiffOn ℝ ∞ A Wρ := by
    have hgeo := contMDiffOn_shortGeodesic_of_sectional_intrinsic_radius
      g hEnorm hK hρ hsmall hinj hsec
    exact (he.contMDiff.comp_contMDiffOn
      (hgeo.comp htuple (fun _ hz => hz.2))).contDiffOn
  obtain ⟨T, hT, hTc, hTeq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      hC hWρ hCW hA
  obtain ⟨B, hB⟩ := (hT.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hTc.fderiv (𝕜 := ℝ))
  refine ⟨hCne, hC, r, O, T, max B 0, hO, heO, hr, hleft, hT, hTc,
    hTeq, le_max_right _ _, fun z => (hB z).trans (le_max_left _ _), ?_⟩
  intro t ht s hs
  have hz : pack (t, s) ∈ C := mem_image_of_mem pack ⟨ht, hs⟩
  have hpoint : T (pack (t, s)) = A (pack (t, s)) :=
    (hTeq.filter_mono (nhds_le_nhdsSet hz)).eq_of_nhds
  rw [hpoint]
  change e (shortGeodesic g hEnorm (r (L (pack (t, s))))
    (r (R (pack (t, s)))) (τ (pack (t, s)))) = _
  rw [hLp, hRp, hτp, hleft, hleft]

end DifferentialGeometry.Geometry
end

end
end

section
noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Topology ENNReal ContDiff

namespace DeGiorgi

/-- Time and the two actual constantly padded boundary curves, in finite
Euclidean coordinates suited to the existing vector Sobolev chain rule. -/
private def paddedRectangleCoordinates {n : ℕ}
    (u v : ℝ → EuclideanSpace ℝ (Fin n)) (β : ℝ → ℝ) {a b h : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) :=
  WithLp.toLp 2 (Sum.elim (fun _ : Unit => IccExtend hh (fun y : Icc 0 h => β y) (x 0))
    (Sum.elim
      (fun j => IccExtend hab (fun y : Icc a b => u y) (x 1) j)
      (fun j => IccExtend hab (fun y : Icc a b => v y) (x 1) j)))

private theorem rectangle_norm_le_abs_coordinates (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ |x 0| + |x 1| := by
  have hs : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  apply (sq_le_sq₀ (norm_nonneg x) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [hs, add_sq, sq_abs, sq_abs]
  nlinarith only [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

/-- Construct composition-ready H1 coordinates on a larger shifted rectangle.
The same packed map retains the original boundary data on the closed original
rectangle, whose compact image lies over time in `[0,1]`. Exact stored gradients
and their unchanged restriction to the auxiliary ball are retained. -/
private theorem exists_paddedRectangleCoordinates_witnesses {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h) {β : ℝ → ℝ}
    (hβ : AbsolutelyContinuousOnInterval β 0 h)
    (hdβ : MemLp (deriv β) 2 (volume.restrict (Icc 0 h)))
    (hβrange : ∀ t ∈ Icc 0 h, β t ∈ Icc (0 : ℝ) 1)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b))) :
    let R := 1 + h + |a| + |b|
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo (-(2 * R)) (2 * R) ∧ x 1 ∈ Ioo (-(2 * R)) (2 * R)}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Z := paddedRectangleCoordinates u v β hab.le hh.le
    0 < R ∧ IsOpen Ω ∧ Q ⊆ Metric.ball 0 R ∧ Metric.closedBall 0 R ⊆ Ω ∧
      Continuous Z ∧ IsCompact (Z '' Q) ∧
      (∀ x ∈ Q, Z x (Sum.inl ()) ∈ Icc (0 : ℝ) 1 ∧
        ∀ j, Z x (Sum.inr (Sum.inl j)) = u (x 1) j ∧
          Z x (Sum.inr (Sum.inr j)) = v (x 1) j) ∧
      ∃ hZ : ∀ i : Unit ⊕ (Fin n ⊕ Fin n), MemW1pWitness 2 (fun x => Z x i) Ω,
        (∀ x, (hZ (Sum.inl ())).weakGrad x 0 =
          deriv (IccExtend hh.le (fun y : Icc 0 h => β y)) (x 0) ∧
          (hZ (Sum.inl ())).weakGrad x 1 = 0 ∧
          ∀ j, (hZ (Sum.inr (Sum.inl j))).weakGrad x 0 = 0 ∧
            (hZ (Sum.inr (Sum.inl j))).weakGrad x 1 =
              deriv (IccExtend hab.le (fun y : Icc a b => u y)) (x 1) j ∧
            (hZ (Sum.inr (Sum.inr j))).weakGrad x 0 = 0 ∧
            (hZ (Sum.inr (Sum.inr j))).weakGrad x 1 =
              deriv (IccExtend hab.le (fun y : Icc a b => v y)) (x 1) j) ∧
        ∃ hB : ∀ i : Unit ⊕ (Fin n ⊕ Fin n),
            MemW1pWitness 2 (fun x => Z x i) (Metric.ball 0 R),
          ∀ i x, (hB i).weakGrad x = (hZ i).weakGrad x := by
  let R : ℝ := 1 + h + |a| + |b|
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo (-(2 * R)) (2 * R) ∧ x 1 ∈ Ioo (-(2 * R)) (2 * R)}
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
  let Z := paddedRectangleCoordinates u v β hab.le hh.le
  let ubar := IccExtend hab.le (fun y : Icc a b => u y)
  let vbar := IccExtend hab.le (fun y : Icc a b => v y)
  have hR : 0 < R := by dsimp [R]; positivity
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hQball : Q ⊆ Metric.ball 0 R := by
    intro x hx
    have h0 : |x 0| ≤ h := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
    have h1 : |x 1| ≤ |a| + |b| := by
      apply abs_le.mpr
      constructor
      · linarith [hx.2.1, neg_abs_le a, abs_nonneg b]
      · linarith [hx.2.2, le_abs_self b, abs_nonneg a]
    have hn := rectangle_norm_le_abs_coordinates x
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hballΩ : Metric.closedBall 0 R ⊆ Ω := by
    intro x hx
    have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hc (i : Fin 2) : |x i| < 2 * R := by
      have hi : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith
    exact ⟨abs_lt.mp (hc 0), abs_lt.mp (hc 1)⟩
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hvc : ContinuousOn v (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hv.continuousOn
  have hucbar : Continuous ubar := continuous_IccExtend_iff.mpr huc.domRestrict
  have hvcbar : Continuous vbar := continuous_IccExtend_iff.mpr hvc.domRestrict
  let βbar := IccExtend hh.le (fun y : Icc 0 h => β y)
  have hβc : ContinuousOn β (Icc 0 h) := by
    simpa only [uIcc_of_le hh.le] using hβ.continuousOn
  have hβbar : Continuous βbar := continuous_IccExtend_iff.mpr hβc.domRestrict
  have hZc : Continuous Z := by
    apply (PiLp.continuous_toLp 2 (fun _ : Unit ⊕ (Fin n ⊕ Fin n) => ℝ)).comp
    apply continuous_pi
    intro i
    rcases i with q | (j | j)
    · exact hβbar.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (hucbar.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (hvcbar.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hQc : IsCompact Q :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
      (hQball.trans Metric.ball_subset_closedBall)
  refine ⟨hR, hΩ, hQball, hballΩ, hZc, hQc.image hZc, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, fun j => ?_⟩
    · change βbar (x 0) ∈ Icc (0 : ℝ) 1
      dsimp only [βbar]
      rw [IccExtend_of_mem hh.le _ hx.1]
      exact hβrange (x 0) hx.1
    · constructor
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z j)
          (IccExtend_of_mem hab.le (fun y : Icc a b => u y) hx.2)
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z j)
          (IccExtend_of_mem hab.le (fun y : Icc a b => v y) hx.2)
  · have hlength : -(2 * R) < 2 * R := by linarith
    have huAC : AbsolutelyContinuousOnInterval ubar (-(2 * R)) (2 * R) :=
      hu.iccExtend hab.le _ _
    have hvAC : AbsolutelyContinuousOnInterval vbar (-(2 * R)) (2 * R) :=
      hv.iccExtend hab.le _ _
    have hduI : MemLp (deriv ubar) 2 (volume.restrict (Icc (-(2 * R)) (2 * R))) :=
      (hdu.deriv_iccExtend hab.le).mono_measure Measure.restrict_le_self
    have hdvI : MemLp (deriv vbar) 2 (volume.restrict (Icc (-(2 * R)) (2 * R))) :=
      (hdv.deriv_iccExtend hab.le).mono_measure Measure.restrict_le_self
    let hU (j : Fin n) : MemW1pWitness 2
        (fun x : EuclideanSpace ℝ (Fin 2) => ubar (x 1) j) Ω :=
      (MemW1pWitness.ofAbsolutelyContinuousComponent
        hlength huAC hduI j).constantAxialExtension (-(2 * R)) (2 * R)
    let hV (j : Fin n) : MemW1pWitness 2
        (fun x : EuclideanSpace ℝ (Fin 2) => vbar (x 1) j) Ω :=
      (MemW1pWitness.ofAbsolutelyContinuousComponent
        hlength hvAC hdvI j).constantAxialExtension (-(2 * R)) (2 * R)
    obtain ⟨ht, htgrad⟩ := exists_ac_rectangle_time_coordinate_witness
      (c := -(2 * R)) (d := 2 * R) hlength (hβ.iccExtend hh.le _ _)
      ((hdβ.deriv_iccExtend hh.le).mono_measure Measure.restrict_le_self)
    let hZ : ∀ i : Unit ⊕ (Fin n ⊕ Fin n), MemW1pWitness 2 (fun x => Z x i) Ω :=
      fun i => by
        rcases i with q | (j | j)
        · exact ht
        · exact hU j
        · exact hV j
    refine ⟨hZ, ?_, ?_⟩
    · intro x
      refine ⟨(htgrad x).1, (htgrad x).2, fun j => ?_⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨fun i => (hZ i).restrict Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans hballΩ), ?_⟩
      exact fun _ _ => rfl

end DeGiorgi

end
end

section
section
noncomputable section
open Bundle Filter Function Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold Topology ContDiff ENNReal

namespace DeGiorgi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : N → Type _)]
variable [PseudoEMetricSpace N] [IsRiemannianManifold I N] [CompleteSpace N]
variable [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)]

/-- The literal canonical interpolation of two actual AC target curves has
constructed H1 coordinate witnesses. The ball and rectangle witnesses have
the same stored gradients, given by the actual extension chain rule. The
extension agrees near every packed closed-rectangle point with the actual
retraction/short-geodesic composition; its finite ambient derivative bound
is qualitative membership data, not an intrinsic energy constant. -/
private theorem exists_shortGeodesic_ac_rectangle_witnesses
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b h : ℝ} (hab : a < b) (hh : 0 < h) {β : ℝ → ℝ}
    (hβ : AbsolutelyContinuousOnInterval β 0 h)
    (hdβ : MemLp (deriv β) 2 (volume.restrict (Icc 0 h)))
    (hβrange : ∀ t ∈ Icc 0 h, β t ∈ Icc (0 : ℝ) 1)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun s => e (V s))) 2 (volume.restrict (Icc a b)))
    (hclose : ∀ s ∈ Icc a b, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ) :
    let R := 1 + h + |a| + |b|
    let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let Z := paddedRectangleCoordinates (fun s => e (U s)) (fun s => e (V s)) β hab.le hh.le
    let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
      shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (β (x 0))
    let G₀ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
      WithLp.toLp 2 (Sum.elim (fun _ : Unit =>
        deriv (IccExtend hh.le (fun y : Icc 0 h => β y)) (x 0))
        (Sum.elim (fun _ => 0) (fun _ => 0)))
    let G₁ : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
      WithLp.toLp 2 (Sum.elim (fun _ : Unit => 0)
        (Sum.elim
          (fun j => deriv (IccExtend hab.le (fun y : Icc a b => e (U y))) (x 1) j)
          (fun j => deriv (IccExtend hab.le (fun y : Icc a b => e (V y))) (x 1) j)))
    0 < R ∧ Qcl ⊆ Metric.ball 0 R ∧ ContinuousOn w Qcl ∧
      ∃ (r : EuclideanSpace ℝ (Fin n) → N) (O : Set (EuclideanSpace ℝ (Fin n)))
        (T : EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) → EuclideanSpace ℝ (Fin n))
        (B : ℝ),
        IsOpen O ∧ range e ⊆ O ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r O ∧
        LeftInverse r e ∧ ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
        0 ≤ B ∧ (∀ z, ‖fderiv ℝ T z‖ ≤ B) ∧
        (∀ x ∈ Qcl, T =ᶠ[𝓝 (Z x)] (fun z => e (shortGeodesic g hEnorm
          (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))))
          (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))))
          (z (Sum.inl ()))))) ∧
        (∀ x ∈ Qcl, T (Z x) = e (w x)) ∧
        ∃ hY : ∀ j : Fin n, MemW1pWitness 2 (fun x => T (Z x) j) (Metric.ball 0 R),
          ∃ hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q,
            (∀ j x, (hw j).weakGrad x = (hY j).weakGrad x) ∧
            (∀ j x, (hw j).weakGrad x 0 = (fderiv ℝ T (Z x) (G₀ x)) j) ∧
            ∀ j x, (hw j).weakGrad x 1 = (fderiv ℝ T (Z x) (G₁ x)) j := by
  classical
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s => e (U s)
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s => e (V s)
  let R : ℝ := 1 + h + |a| + |b|
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo (-(2 * R)) (2 * R) ∧ x 1 ∈ Ioo (-(2 * R)) (2 * R)}
  let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
  let Z := paddedRectangleCoordinates u v β hab.le hh.le
  let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
    shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (β (x 0))
  let G₀ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
    WithLp.toLp 2 (Sum.elim (fun _ : Unit =>
        deriv (IccExtend hh.le (fun y : Icc 0 h => β y)) (x 0))
      (Sum.elim (fun _ => 0) (fun _ => 0)))
  let G₁ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
    WithLp.toLp 2 (Sum.elim (fun _ : Unit => 0)
      (Sum.elim
        (fun j => deriv (IccExtend hab.le (fun y : Icc a b => u y)) (x 1) j)
        (fun j => deriv (IccExtend hab.le (fun y : Icc a b => v y)) (x 1) j)))
  change 0 < R ∧ Qcl ⊆ Metric.ball 0 R ∧ ContinuousOn w Qcl ∧ _
  obtain ⟨hR, hΩ, hQball, hballΩ, hZc, _hZcompact, hcoords,
    hZ, hZgrad, _hB, _hBgrad⟩ :=
    exists_paddedRectangleCoordinates_witnesses hab hh hβ hdβ hβrange hu hv hdu hdv
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hvc : ContinuousOn v (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hv.continuousOn
  have hU : ContinuousOn U (Icc a b) := hemb.continuousOn_iff.mpr huc
  have hV : ContinuousOn V (Icc a b) := hemb.continuousOn_iff.mpr hvc
  let pack : ℝ × ℝ → EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun z =>
    WithLp.toLp 2 (Sum.elim (fun _ : Unit => z.1)
      (Sum.elim (fun j => e (U z.2) j) (fun j => e (V z.2) j)))
  let C := pack '' (Icc (0 : ℝ) 1 ×ˢ Icc a b)
  obtain ⟨_hCne, _hC, r, O, T, B, hO, heO, hr, hleft, hT, hTc, hTeq,
    hBpos, hbound, hvalues⟩ :=
    IsRiemannianIsometricImmersion.exists_compact_shortGeodesic_extension
      hEnorm he hemb hK hρ hsmall hinj hsec hab.le hU hV hclose
  have hZpack (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Qcl) :
      Z x = pack (β (x 0), x 1) := by
    apply PiLp.ext
    intro i
    rcases i with q | (j | j)
    · exact IccExtend_of_mem hh.le (fun y : Icc 0 h => β y) hx.1
    · exact ((hcoords x hx).2 j).1
    · exact ((hcoords x hx).2 j).2
  have hZC (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Qcl) : Z x ∈ C := by
    rw [hZpack x hx]
    exact mem_image_of_mem pack ⟨hβrange (x 0) hx.1, hx.2⟩
  have hnear (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Qcl) :
      T =ᶠ[𝓝 (Z x)] (fun z => e (shortGeodesic g hEnorm
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))))
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))))
        (z (Sum.inl ())))) :=
    hTeq.filter_mono (nhds_le_nhdsSet (hZC x hx))
  have heq (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Qcl) : T (Z x) = e (w x) := by
    rw [hZpack x hx]
    exact hvalues (β (x 0)) (hβrange (x 0) hx.1) (x 1) hx.2
  have hwcont : ContinuousOn w Qcl := by
    apply hemb.continuousOn_iff.mpr
    exact ((hT.continuous.comp hZc).continuousOn).congr (fun x hx => (heq x hx).symm)
  obtain ⟨hY, hYgrad⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball
    hΩ hZ T (hT.of_le (by simp)) hbound hballΩ
  have hQopen : IsOpen Q :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hQcl : Q ⊆ Qcl := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩,
    ⟨hx.2.1.le, hx.2.2.le⟩⟩
  let hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q := fun j =>
    ((hY j).restrict hQopen (hQcl.trans hQball)).congr (by
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with x hx
      exact congrArg (fun y : EuclideanSpace ℝ (Fin n) => y j) (heq x (hQcl hx)))
  have hcol₀ (x : EuclideanSpace ℝ (Fin 2)) :
      WithLp.toLp 2 (fun i => (hZ i).weakGrad x 0) = G₀ x := by
    apply PiLp.ext
    intro i
    rcases i with q | (j | j)
    · cases q
      exact (hZgrad x).1
    · exact ((hZgrad x).2.2 j).1
    · exact ((hZgrad x).2.2 j).2.2.1
  have hcol₁ (x : EuclideanSpace ℝ (Fin 2)) :
      WithLp.toLp 2 (fun i => (hZ i).weakGrad x 1) = G₁ x := by
    apply PiLp.ext
    intro i
    rcases i with q | (j | j)
    · cases q
      exact (hZgrad x).2.1
    · exact ((hZgrad x).2.2 j).2.1
    · exact ((hZgrad x).2.2 j).2.2.2
  refine ⟨hR, hQball, hwcont, r, O, T, B, hO, heO, hr, hleft, hT, hTc, hBpos, hbound,
    hnear, heq, hY, hw, fun _ _ => rfl, ?_, ?_⟩
  · intro j x
    change (hY j).weakGrad x 0 = _
    rw [hYgrad j x 0, hcol₀ x]
  · intro j x
    change (hY j).weakGrad x 1 = _
    rw [hYgrad j x 1, hcol₁ x]

end DeGiorgi
end

end
end

section
section
noncomputable section
open Bundle Filter Function Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry

private def shortGeodesicHorizontalPack (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Sum.elim (fun _ : Unit => 0)
        (Sum.elim (fun j => z.1 j) (fun j => z.2 j)))
      map_add' := by
        intro x y
        ext i
        rcases i with i | (i | i) <;> simp
      map_smul' := by
        intro c x
        ext i
        rcases i with i | (i | i) <;> simp }

private def shortGeodesicVerticalPack (n : ℕ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => WithLp.toLp 2 (Sum.elim (fun _ : Unit => t)
        (Sum.elim (fun _ : Fin n => 0) (fun _ : Fin n => 0)))
      map_add' := by
        intro x y
        ext i
        rcases i with i | (i | i) <;> simp
      map_smul' := by
        intro c x
        ext i
        rcases i with i | (i | i) <;> simp }

/-- Convert the ordinary derivative of an actual manifold composition. -/
private theorem packed_fderiv_comp_manifold_apply
    {A B E H N : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    {r : A → N} {f : N → B} {z : A}
    (hr : MDifferentiableAt 𝓘(ℝ, A) I r z)
    (hf : MDifferentiableAt I 𝓘(ℝ, B) f (r z)) (w : A) :
    fderiv ℝ (f ∘ r) z w =
      mfderiv I 𝓘(ℝ, B) f (r z) (mfderiv 𝓘(ℝ, A) I r z w) := by
  have h := mfderiv_comp z hf hr
  rw [mfderiv_eq_fderiv] at h
  have hw := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (r z))
    (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))) h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using! hw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : N → Type _)]
variable [PseudoEMetricSpace N] [IsRiemannianManifold I N] [CompleteSpace N]
variable [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]
  [RiemannianBundle (TangentSpace I : N → Type _)] [PseudoEMetricSpace N] [IsRiemannianManifold I N]
  [CompleteSpace N] [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)] in
private theorem norm_mfderiv_isometricImmersion
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (p : N) (v : TangentSpace I p) :
    ‖(show EuclideanSpace ℝ (Fin n) from mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      e p v)‖ = Real.sqrt (g.inner p v v) := by
  have hmetric := he.inner_map p v v
  change inner ℝ
      (show EuclideanSpace ℝ (Fin n) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p v)
      (show EuclideanSpace ℝ (Fin n) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p v) = _ at hmetric
  rw [real_inner_self_eq_norm_sq] at hmetric
  rw [← hmetric, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_fderiv_shortGeodesic_retraction_pair_le
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N, ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {r : EuclideanSpace ℝ (Fin n) → N} (x y u v : EuclideanSpace ℝ (Fin n))
    (hrx : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r x)
    (hry : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r y)
    (hxy : riemannianEDist I (r x) (r y) < ENNReal.ofReal ρ)
    (hu : fderiv ℝ (e ∘ r) x u = u) (hv : fderiv ℝ (e ∘ r) y v = v)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      e (shortGeodesic g hEnorm (r z.1) (r z.2) τ)) (x, y) (u, v)‖ ≤
      2 * ((1 - τ) * ‖u‖ + τ * ‖v‖) := by
  let F := EuclideanSpace ℝ (Fin n)
  let D : Set (N × N) := {z | riemannianEDist I z.1 z.2 < ENNReal.ofReal ρ}
  have hD : IsOpen D := by
    let : PseudoEMetricSpace N := .ofRiemannianMetric I N
    change IsOpen {z : N × N | edist z.1 z.2 < ENNReal.ofReal ρ}
    exact isOpen_lt (continuous_fst.edist continuous_snd) continuous_const
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ.le
  have hsq := mul_self_le_mul_self hKρ hshort
  have hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hcap : K ^ 2 * ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hsq]
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact hcap.trans_lt
      ((sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_pos Real.pi_pos).le).mpr hpi)
  let G : N × N → N := fun z => shortGeodesic g hEnorm z.1 z.2 τ
  have hGon : ContMDiffOn (I.prod I) I ∞ G D :=
    (contMDiffOn_shortGeodesic_of_sectional_intrinsic_radius
      g hEnorm hK hρ hsmall hinj hsec).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => hz)
  have hG : MDifferentiableAt (I.prod I) I G (r x, r y) :=
    ((hGon (r x, r y) hxy).contMDiffAt (hD.mem_nhds hxy)).mdifferentiableAt
      (by simp)
  have hpair : MDifferentiableAt 𝓘(ℝ, F × F) (I.prod I) (Prod.map r r) (x, y) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hrx.prodMap hry
  have hpairv : mfderiv 𝓘(ℝ, F × F) (I.prod I) (Prod.map r r) (x, y) (u, v) =
      (mfderiv 𝓘(ℝ, F) I r x u, mfderiv 𝓘(ℝ, F) I r y v) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMap hrx hry]
    rfl
  have hediff : MDifferentiableAt I 𝓘(ℝ, F) e (G (r x, r y)) :=
    he.contMDiff.mdifferentiableAt (by simp)
  have hchain := packed_fderiv_comp_manifold_apply hpair
    (hediff.comp (r x, r y) hG) (u, v)
  change fderiv ℝ (fun z : F × F => e (G (r z.1, r z.2))) (x, y) (u, v) =
    mfderiv (I.prod I) 𝓘(ℝ, F) (e ∘ G) (r x, r y)
      (mfderiv 𝓘(ℝ, F × F) (I.prod I) (Prod.map r r) (x, y) (u, v)) at hchain
  rw [hpairv] at hchain
  erw [mfderiv_comp_apply (r x, r y) hediff hG] at hchain
  rw [hchain, norm_mfderiv_isometricImmersion he]
  have hb := shortGeodesic_mfderiv_norm_le_two_endpoint_interpolation
    g hEnorm hK hρ hshort hinj hsec (r x) (r y) hxy
    (mfderiv 𝓘(ℝ, F) I r x u) (mfderiv 𝓘(ℝ, F) I r y v) hτ
  rw [he.sqrt_inner_mfderiv_retraction_eq_norm_of_fixed hrx u hu,
    he.sqrt_inner_mfderiv_retraction_eq_norm_of_fixed hry v hv] at hb
  exact hb

/-- The horizontal derivative of the actual packed extension has the intrinsic
weighted endpoint bound. The fixed-direction equations are tangent conditions,
not hypotheses on the size of the desired derivative. In the application,
x = e(p), y = e(q), and the actual retraction fixes both embedded points. -/
private theorem IsRiemannianIsometricImmersion.norm_fderiv_packed_shortGeodesic_horizontal_le
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N, ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {r : EuclideanSpace ℝ (Fin n) → N} (x y u v : EuclideanSpace ℝ (Fin n))
    (hrx : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r x)
    (hry : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r y)
    (hxy : riemannianEDist I (r x) (r y) < ENNReal.ofReal ρ)
    (hu : fderiv ℝ (e ∘ r) x u = u) (hv : fderiv ℝ (e ∘ r) y v = v)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let pack : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun t z w =>
      WithLp.toLp 2 (Sum.elim (fun _ : Unit => t)
        (Sum.elim (fun j => z j) (fun j => w j)))
    ∀ {T : EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) → EuclideanSpace ℝ (Fin n)},
      DifferentiableAt ℝ T (pack τ x y) →
      T =ᶠ[𝓝 (pack τ x y)] (fun z => e (shortGeodesic g hEnorm
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))))
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))))
        (z (Sum.inl ())))) →
      ‖fderiv ℝ T (pack τ x y) (pack 0 u v)‖ ≤
        2 * ((1 - τ) * ‖u‖ + τ * ‖v‖) := by
  dsimp only
  intro T hTdiff hT
  let F := EuclideanSpace ℝ (Fin n)
  let P := EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n))
  let J : F × F → P := fun z =>
    shortGeodesicVerticalPack n τ + shortGeodesicHorizontalPack n z
  have hJ : HasFDerivAt J (shortGeodesicHorizontalPack n) (x, y) :=
    (shortGeodesicHorizontalPack n).hasFDerivAt.const_add _
  have hJval (z : F × F) : J z = WithLp.toLp 2
      (Sum.elim (fun _ : Unit => τ)
        (Sum.elim (fun j => z.1 j) (fun j => z.2 j))) := by
    ext i
    rcases i with i | (i | i) <;> simp [J, shortGeodesicVerticalPack,
      shortGeodesicHorizontalPack]
  have hnear : (T ∘ J) =ᶠ[𝓝 (x, y)]
      (fun z : F × F => e (shortGeodesic g hEnorm (r z.1) (r z.2) τ)) := by
    have hJt : Tendsto J (𝓝 (x, y)) (𝓝 (J (x, y))) := hJ.continuousAt
    rw [hJval] at hJt
    filter_upwards [hT.comp_tendsto hJt] with z hz
    have hL : WithLp.toLp 2 (fun j => J z (Sum.inr (Sum.inl j))) = z.1 := by
      ext j
      rw [hJval]
      rfl
    have hR : WithLp.toLp 2 (fun j => J z (Sum.inr (Sum.inr j))) = z.2 := by
      ext j
      rw [hJval]
      rfl
    have ht : J z (Sum.inl ()) = τ := by rw [hJval]; rfl
    change T (J z) = _ at hz ⊢
    simpa only [Function.comp_apply, hL, hR, ht] using hz
  have hTd : DifferentiableAt ℝ T (J (x, y)) := by
    rw [hJval]
    exact hTdiff
  have hderiv := congrArg (fun D => D (u, v)) (fderiv_comp (x, y) hTd
    hJ.differentiableAt)
  rw [hJ.fderiv, ContinuousLinearMap.comp_apply, hJval] at hderiv
  have hb := norm_fderiv_shortGeodesic_retraction_pair_le
    hEnorm he hK hρ hshort hinj hsec x y u v hrx hry hxy hu hv hτ
  rw [← hnear.fderiv_eq] at hb
  rw [hderiv] at hb
  exact hb

/-- The vertical packed derivative is intrinsic distance times the absolute
value of the actual scalar time direction. This uses the same extension and
canonical geodesic, includes equal endpoints, and needs neither an ambient
derivative bound nor tangency inputs. -/
private theorem IsRiemannianIsometricImmersion.norm_fderiv_packed_shortGeodesic_vertical
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    {r : EuclideanSpace ℝ (Fin n) → N} (x y : EuclideanSpace ℝ (Fin n))
    (hxy : riemannianEDist I (r x) (r y) ≠ ⊤) (τ c : ℝ) :
    let pack : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun t z w =>
      WithLp.toLp 2 (Sum.elim (fun _ : Unit => t)
        (Sum.elim (fun j => z j) (fun j => w j)))
    ∀ {T : EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) → EuclideanSpace ℝ (Fin n)},
      DifferentiableAt ℝ T (pack τ x y) →
      T =ᶠ[𝓝 (pack τ x y)] (fun z => e (shortGeodesic g hEnorm
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inl j)))))
        (r (WithLp.toLp 2 (fun j => z (Sum.inr (Sum.inr j)))))
        (z (Sum.inl ())))) →
      ‖fderiv ℝ T (pack τ x y) (pack c 0 0)‖ =
        |c| * (riemannianEDist I (r x) (r y)).toReal := by
  dsimp only
  intro T hTdiff hT
  let F := EuclideanSpace ℝ (Fin n)
  let P := EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n))
  let J : ℝ → P := fun t =>
    shortGeodesicHorizontalPack n (x, y) + shortGeodesicVerticalPack n t
  have hJ : HasFDerivAt J (shortGeodesicVerticalPack n) τ :=
    (shortGeodesicVerticalPack n).hasFDerivAt.const_add _
  have hJval (t : ℝ) : J t = WithLp.toLp 2
      (Sum.elim (fun _ : Unit => t)
        (Sum.elim (fun j => x j) (fun j => y j))) := by
    ext i
    rcases i with i | (i | i) <;> simp [J, shortGeodesicVerticalPack,
      shortGeodesicHorizontalPack]
  let γ : ℝ → N := shortGeodesic g hEnorm (r x) (r y)
  have hnear : (T ∘ J) =ᶠ[𝓝 τ] e ∘ γ := by
    have hJt : Tendsto J (𝓝 τ) (𝓝 (J τ)) := hJ.continuousAt
    rw [hJval] at hJt
    filter_upwards [hT.comp_tendsto hJt] with t ht
    have hL : WithLp.toLp 2 (fun j => J t (Sum.inr (Sum.inl j))) = x := by
      ext j
      rw [hJval]
      rfl
    have hR : WithLp.toLp 2 (fun j => J t (Sum.inr (Sum.inr j))) = y := by
      ext j
      rw [hJval]
      rfl
    have htime : J t (Sum.inl ()) = t := by rw [hJval]; rfl
    change T (J t) = e (γ t)
    change T (J t) = _ at ht
    simpa only [Function.comp_apply, hL, hR, htime, γ] using ht
  have hTd : DifferentiableAt ℝ T (J τ) := by
    rw [hJval]
    exact hTdiff
  have hderiv := congrArg (fun D => D c)
    (fderiv_comp τ hTd hJ.differentiableAt)
  rw [hJ.fderiv, ContinuousLinearMap.comp_apply, hJval] at hderiv
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ :=
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm (r x)
      (minimizingLog g hEnorm (r x) (r y))).mdifferentiableAt (by simp)
  have hspeed : ‖fderiv ℝ (e ∘ γ) τ (1 : ℝ)‖ =
      (riemannianEDist I (r x) (r y)).toReal := by
    rw [packed_fderiv_comp_manifold_apply hγ
      (he.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ),
      norm_mfderiv_isometricImmersion he]
    exact shortGeodesic_speed g hEnorm hxy τ
  have hscale : ‖fderiv ℝ (e ∘ γ) τ c‖ =
      |c| * (riemannianEDist I (r x) (r y)).toReal := by
    have hvec : c = c • (1 : ℝ) := by simp
    rw [hvec, map_smul, norm_smul, Real.norm_eq_abs, hspeed]
    simp only [smul_eq_mul, mul_one]
  rw [← hnear.fderiv_eq, hderiv] at hscale
  exact hscale

end DifferentialGeometry.Geometry
end

end
end

section
section
noncomputable section
open Bundle Filter Function Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold Topology ContDiff ENNReal

namespace DeGiorgi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : N → Type _)]
variable [PseudoEMetricSpace N] [IsRiemannianManifold I N] [CompleteSpace N]
variable [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)]

/-- The SAME actual canonical rectangle has H1 coordinate witnesses with
intrinsic quantitative energy. The squared endpoint discrepancy is intrinsic
and its integrability is derived from actual continuous short pairs. The
two horizontal time moments and the squared time-speed moment are retained
exactly. No ambient extension constant occurs. -/
private theorem exists_shortGeodesic_ac_rectangle_profile_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b h : ℝ} (hab : a < b) (hh : 0 < h) {β : ℝ → ℝ}
    (hβ : AbsolutelyContinuousOnInterval β 0 h)
    (hdβ : MemLp (deriv β) 2 (volume.restrict (Icc 0 h)))
    (hβrange : ∀ t ∈ Icc 0 h, β t ∈ Icc (0 : ℝ) 1)
    (hβzero : β 0 = 0) (hβone : β h = 1)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun s => e (V s))) 2 (volume.restrict (Icc a b)))
    (hclose : ∀ s ∈ Icc a b, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ) :
    let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
      shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (β (x 0))
    let d : ℝ → ℝ := fun s => (riemannianEDist I (U s) (V s)).toReal
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s => WithLp.toLp 2 ![t, s]
    ContinuousOn w Qcl ∧
      (∀ s ∈ Icc a b, w (point 0 s) = U s ∧ w (point h s) = V s) ∧
      (∀ t ∈ Icc 0 h,
        w (point t a) = shortGeodesic g hEnorm (U a) (V a) (β t) ∧
        w (point t b) = shortGeodesic g hEnorm (U b) (V b) (β t)) ∧
      IntegrableOn (fun s => d s ^ 2) (Icc a b) ∧
      ∃ hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q,
        IntegrableOn (weakEnergyDensity hw) Q ∧
        (∀ᵐ x ∂volume.restrict Q,
          ‖weakGradientColumn hw x 0‖ = |deriv β (x 0)| * d (x 1) ∧
          ‖weakGradientColumn hw x 1‖ ≤
            2 * ((1 - β (x 0)) * ‖deriv (fun s => e (U s)) (x 1)‖ +
              (β (x 0)) * ‖deriv (fun s => e (V s)) (x 1)‖) ∧
          weakEnergyDensity hw x ≤
          4 * ((1 - β (x 0)) * ‖deriv (fun s => e (U s)) (x 1)‖ ^ 2 +
            (β (x 0)) * ‖deriv (fun s => e (V s)) (x 1)‖ ^ 2) +
              (deriv β (x 0)) ^ 2 * d (x 1) ^ 2) ∧
        (∫ x in Q, weakEnergyDensity hw x) ≤
          4 * ((h - ∫ t in Icc 0 h, β t) *
            (∫ s in Icc a b, ‖deriv (fun t => e (U t)) s‖ ^ 2) +
            (∫ t in Icc 0 h, β t) *
            (∫ s in Icc a b, ‖deriv (fun t => e (V t)) s‖ ^ 2)) +
              (∫ t in Icc 0 h, (deriv β t) ^ 2) * ∫ s in Icc a b, d s ^ 2 := by
  classical
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s => e (U s)
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s => e (V s)
  let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
  let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
    shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (β (x 0))
  let d : ℝ → ℝ := fun s => (riemannianEDist I (U s) (V s)).toReal
  let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s => WithLp.toLp 2 ![t, s]
  let Z := paddedRectangleCoordinates u v β hab.le hh.le
  let pack : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun t z z' =>
    WithLp.toLp 2 (Sum.elim (fun _ : Unit => t)
      (Sum.elim (fun j => z j) (fun j => z' j)))
  let G₀ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
    pack (deriv (IccExtend hh.le (fun y : Icc 0 h => β y)) (x 0)) 0 0
  let G₁ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Unit ⊕ (Fin n ⊕ Fin n)) := fun x =>
    pack 0 (deriv (IccExtend hab.le (fun y : Icc a b => u y)) (x 1))
      (deriv (IccExtend hab.le (fun y : Icc a b => v y)) (x 1))
  change ContinuousOn w Qcl ∧ _
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ.le
  have hsq := mul_self_le_mul_self hKρ hshort
  have hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hcap : K ^ 2 * ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hsq]
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact hcap.trans_lt
      ((sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_pos Real.pi_pos).le).mpr hpi)
  obtain ⟨_hR, _hQball, hwc, r, O, T, B, hO, heO, hr, hleft, hT, _hTc,
    _hBpos, _hbound, hnear, _hvalues, _hY, hw, _hgrad, hcol₀, hcol₁⟩ :=
    exists_shortGeodesic_ac_rectangle_witnesses
      hEnorm he hemb hK hρ hsmall hinj hsec hab hh hβ hdβ hβrange hu hv hdu hdv hclose
  have hbottomtop : ∀ s ∈ Icc a b,
      w (point 0 s) = U s ∧ w (point h s) = V s := by
    intro s hs
    constructor
    · change shortGeodesic g hEnorm (U s) (V s) (β 0) = U s
      rw [hβzero]
      exact shortGeodesic_zero g hEnorm (U s) (V s)
    · change shortGeodesic g hEnorm (U s) (V s) (β h) = V s
      rw [hβone]
      exact shortGeodesic_one g hEnorm (ne_top_of_lt (hclose s hs))
  have hsides : ∀ t ∈ Icc 0 h,
      w (point t a) = shortGeodesic g hEnorm (U a) (V a) (β t) ∧
      w (point t b) = shortGeodesic g hEnorm (U b) (V b) (β t) := by
    intro t _
    exact ⟨rfl, rfl⟩
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hvc : ContinuousOn v (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hv.continuousOn
  have hU : ContinuousOn U (Icc a b) := hemb.continuousOn_iff.mpr huc
  have hV : ContinuousOn V (Icc a b) := hemb.continuousOn_iff.mpr hvc
  have hed : ContinuousOn (fun s => riemannianEDist I (U s) (V s)) (Icc a b) := by
    let : PseudoEMetricSpace N := .ofRiemannianMetric I N
    exact continuous_edist.comp_continuousOn (hU.prodMk hV)
  have hdc : ContinuousOn d (Icc a b) :=
    ENNReal.continuousOn_toReal.comp' hed (fun s hs => ne_top_of_lt (hclose s hs))
  have hD : IntegrableOn (fun s => d s ^ 2) (Icc a b) :=
    (hdc.pow 2).integrableOn_Icc
  have hQopen : IsOpen Q :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hQcl : Q ⊆ Qcl := fun _ hx =>
    ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hZpack (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Qcl) :
      Z x = pack (β (x 0)) (u (x 1)) (v (x 1)) := by
    ext i
    rcases i with i | (j | j)
    · exact IccExtend_of_mem hh.le (fun y : Icc 0 h => β y) hx.1
    · change IccExtend hab.le (fun y : Icc a b => u y) (x 1) j = u (x 1) j
      rw [IccExtend_of_mem hab.le _ hx.2]
    · change IccExtend hab.le (fun y : Icc a b => v y) (x 1) j = v (x 1) j
      rw [IccExtend_of_mem hab.le _ hx.2]
  have htang := he.contMDiff.ae_rectangle_deriv_fixed_by_retraction
    hO heO hr hleft hab.le hu hv 0 h
  let M : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    4 * ((1 - β (x 0)) * ‖deriv u (x 1)‖ ^ 2 +
      (β (x 0)) * ‖deriv v (x 1)‖ ^ 2) + (deriv β (x 0)) ^ 2 * d (x 1) ^ 2
  have hpoint : ∀ᵐ x ∂volume.restrict Q,
      ‖weakGradientColumn hw x 0‖ = |deriv β (x 0)| * d (x 1) ∧
      ‖weakGradientColumn hw x 1‖ ≤
        2 * ((1 - β (x 0)) * ‖deriv u (x 1)‖ + (β (x 0)) * ‖deriv v (x 1)‖) ∧
      weakEnergyDensity hw x ≤ M x := by
    filter_upwards [htang, ae_restrict_mem hQopen.measurableSet] with x htan hx
    rcases htan with ⟨_hux, _hvx, hufix, hvfix, hupad, hvpad⟩
    have hxcl := hQcl hx
    have hτ : β (x 0) ∈ Icc (0 : ℝ) 1 := hβrange (x 0) hxcl.1
    have hru : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r (u (x 1)) :=
      (hr.contMDiffAt (hO.mem_nhds (heO (mem_range_self (U (x 1)))))).mdifferentiableAt
        (by simp)
    have hrv : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I r (v (x 1)) :=
      (hr.contMDiffAt (hO.mem_nhds (heO (mem_range_self (V (x 1)))))).mdifferentiableAt
        (by simp)
    have hxy : riemannianEDist I (r (u (x 1))) (r (v (x 1))) < ENNReal.ofReal ρ := by
      simpa only [u, v, hleft (U (x 1)), hleft (V (x 1))] using hclose (x 1) hxcl.2
    have hTd : DifferentiableAt ℝ T (pack (β (x 0)) (u (x 1)) (v (x 1))) :=
      hT.differentiable (by simp) _
    have hTeq := hnear x hxcl
    change T =ᶠ[𝓝 (Z x)] _ at hTeq
    rw [hZpack x hxcl] at hTeq
    have hhor :=
      IsRiemannianIsometricImmersion.norm_fderiv_packed_shortGeodesic_horizontal_le
        hEnorm he hK hρ hshort hinj hsec (u (x 1)) (v (x 1))
        (deriv u (x 1)) (deriv v (x 1)) hru hrv hxy hufix hvfix hτ hTd hTeq
    have hver :=
      IsRiemannianIsometricImmersion.norm_fderiv_packed_shortGeodesic_vertical
        hEnorm he (u (x 1)) (v (x 1)) (ne_top_of_lt hxy)
          (β (x 0)) (deriv β (x 0)) hTd hTeq
    have hG₁ : G₁ x = pack 0 (deriv u (x 1)) (deriv v (x 1)) := by
      dsimp only [G₁]
      rw [hupad, hvpad]
    have hC₀ : weakGradientColumn hw x 0 = fderiv ℝ T (Z x) (G₀ x) := by
      ext j
      exact hcol₀ j x
    have hC₁ : weakGradientColumn hw x 1 = fderiv ℝ T (Z x) (G₁ x) := by
      ext j
      exact hcol₁ j x
    have hhor' : ‖weakGradientColumn hw x 1‖ ≤
        2 * ((1 - β (x 0)) * ‖deriv u (x 1)‖ + (β (x 0)) * ‖deriv v (x 1)‖) := by
      rw [hC₁, hG₁, hZpack x hxcl]
      exact hhor
    have hver' : ‖weakGradientColumn hw x 0‖ = |deriv β (x 0)| * d (x 1) := by
      rw [hC₀, hZpack x hxcl]
      change ‖fderiv ℝ T _ (pack
        (deriv (IccExtend hh.le (fun y : Icc 0 h => β y)) (x 0)) 0 0)‖ = _
      rw [Set.deriv_IccExtend_of_mem_Ioo hh.le β hx.1]
      simpa only [u, v, hleft (U (x 1)), hleft (V (x 1))] using hver
    have hs := mul_self_le_mul_self (norm_nonneg (weakGradientColumn hw x 1)) hhor'
    have hvariance :
        ((1 - β (x 0)) * ‖deriv u (x 1)‖ + (β (x 0)) * ‖deriv v (x 1)‖) ^ 2 ≤
          (1 - β (x 0)) * ‖deriv u (x 1)‖ ^ 2 +
            (β (x 0)) * ‖deriv v (x 1)‖ ^ 2 := by
      have hn := mul_nonneg (mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2))
        (sq_nonneg (‖deriv u (x 1)‖ - ‖deriv v (x 1)‖))
      nlinarith only [hn]
    have hhs : ‖weakGradientColumn hw x 1‖ ^ 2 ≤
        4 * ((1 - β (x 0)) * ‖deriv u (x 1)‖ ^ 2 +
          (β (x 0)) * ‖deriv v (x 1)‖ ^ 2) := by
      nlinarith only [hs, hvariance]
    refine ⟨hver', hhor', ?_⟩
    rw [weakEnergyDensity, Fin.sum_univ_two, hver']
    calc
      _ ≤ (|deriv β (x 0)| * d (x 1)) ^ 2 +
          4 * ((1 - β (x 0)) * ‖deriv u (x 1)‖ ^ 2 +
            (β (x 0)) * ‖deriv v (x 1)‖ ^ 2) := add_le_add le_rfl hhs
      _ = M x := by dsimp only [M]; rw [mul_pow, sq_abs]; ring
  have hi := integrable_weakEnergyDensity hw
  have hβc : ContinuousOn β (Icc 0 h) := by
    simpa only [uIcc_of_le hh.le] using hβ.continuousOn
  have hβsq : IntegrableOn (fun t => (deriv β t) ^ 2) (Icc 0 h) := by
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hdβ.norm.integrable_sq
  have hmajor := MeasureTheory.integrable_integral_rectangle_profile_energy
    hh hβc.integrableOn_Icc hβsq hdu.norm.integrable_sq hdv.norm.integrable_sq hD
  refine ⟨hwc, hbottomtop, hsides, hD, hw, hi, hpoint, ?_⟩
  calc
    (∫ x in Q, weakEnergyDensity hw x) ≤ ∫ x in Q, M x :=
      integral_mono_ae hi hmajor.1 (hpoint.mono fun _ hx => hx.2.2)
    _ = _ := hmajor.2


/-- The actual affine-time canonical rectangle has H1 witnesses and the intrinsic
energy bound, by specializing the shared AC-profile construction. -/
theorem exists_shortGeodesic_ac_rectangle_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun s => e (V s))) 2 (volume.restrict (Icc a b)))
    (hclose : ∀ s ∈ Icc a b, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ) :
    let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
      shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (x 0 / h)
    let d : ℝ → ℝ := fun s => (riemannianEDist I (U s) (V s)).toReal
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s => WithLp.toLp 2 ![t, s]
    ContinuousOn w Qcl ∧
      (∀ s ∈ Icc a b, w (point 0 s) = U s ∧ w (point h s) = V s) ∧
      (∀ t ∈ Icc 0 h,
        w (point t a) = shortGeodesic g hEnorm (U a) (V a) (t / h) ∧
        w (point t b) = shortGeodesic g hEnorm (U b) (V b) (t / h)) ∧
      IntegrableOn (fun s => d s ^ 2) (Icc a b) ∧
      ∃ hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q,
        IntegrableOn (weakEnergyDensity hw) Q ∧
        (∀ᵐ x ∂volume.restrict Q,
          ‖weakGradientColumn hw x 0‖ = d (x 1) / h ∧
          ‖weakGradientColumn hw x 1‖ ≤
            2 * ((1 - x 0 / h) * ‖deriv (fun s => e (U s)) (x 1)‖ +
              (x 0 / h) * ‖deriv (fun s => e (V s)) (x 1)‖) ∧
          weakEnergyDensity hw x ≤
          4 * ((1 - x 0 / h) * ‖deriv (fun s => e (U s)) (x 1)‖ ^ 2 +
            (x 0 / h) * ‖deriv (fun s => e (V s)) (x 1)‖ ^ 2) +
              h⁻¹ ^ 2 * d (x 1) ^ 2) ∧
        (∫ x in Q, weakEnergyDensity hw x) ≤
          2 * h * ((∫ s in Icc a b, ‖deriv (fun t => e (U t)) s‖ ^ 2) +
            ∫ s in Icc a b, ‖deriv (fun t => e (V t)) s‖ ^ 2) +
              h⁻¹ * ∫ s in Icc a b, d s ^ 2 := by
  have hlin : ContDiff ℝ 1 (fun t : ℝ => t / h) := by fun_prop
  have hβ : AbsolutelyContinuousOnInterval (fun t : ℝ => t / h) 0 h :=
    hlin.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : deriv (fun t : ℝ => t / h) = fun _ => h⁻¹ := by
    funext t
    simp only [deriv_div_const, deriv_id'', one_div]
  have hdβ : MemLp (deriv (fun t : ℝ => t / h)) 2 (volume.restrict (Icc 0 h)) := by
    rw [hderiv]
    exact memLp_const _
  have hβrange : ∀ t ∈ Icc 0 h, t / h ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht.1 hh.le, (div_le_one hh).mpr ht.2⟩
  have hmoment : (∫ t in Icc 0 h, t / h) = h / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_div, integral_id]
    simp only [zero_pow two_ne_zero, sub_zero]
    field_simp [hh.ne']
  have hspeed : (∫ t in Icc 0 h, (deriv (fun s : ℝ => s / h) t) ^ 2) = h⁻¹ := by
    rw [hderiv, setIntegral_const, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
    field_simp [hh.ne']
  obtain ⟨hwc, hends, hsides, hD, hw, hi, hpoint, hbound⟩ :=
    exists_shortGeodesic_ac_rectangle_profile_energy
      hEnorm he hemb hK hρ hshort hinj hsec hab hh hβ hdβ hβrange
      (by simp) (div_self hh.ne') hu hv hdu hdv hclose
  refine ⟨hwc, hends, hsides, hD, hw, hi, ?_, ?_⟩
  · filter_upwards [hpoint] with x hx
    refine ⟨?_, hx.2.1, ?_⟩
    · have hx0 := hx.1
      change ‖weakGradientColumn hw x 0‖ =
        |deriv (fun t : ℝ => t / h) (x 0)| * _ at hx0
      have hdval := congrFun hderiv (x 0)
      rw [hdval, abs_of_pos (inv_pos.mpr hh)] at hx0
      simpa only [div_eq_mul_inv, mul_comm] using hx0
    · simpa only [hderiv] using hx.2.2
  · rw [hmoment, hspeed] at hbound
    convert hbound using 1
    ring


/-- The literal canonical interpolation with constant bottom and top quarters.
Its actual H1 witnesses come from the shared AC time-profile construction;
the collar doubles only the integrated squared vertical speed. -/
theorem exists_collared_shortGeodesic_ac_rectangle_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun s => e (V s))) 2 (volume.restrict (Icc a b)))
    (hclose : ∀ s ∈ Icc a b, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ) :
    let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
      shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (Real.collaredTimeProfile h (x 0))
    let d : ℝ → ℝ := fun s => (riemannianEDist I (U s) (V s)).toReal
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s => WithLp.toLp 2 ![t, s]
    ContinuousOn w Qcl ∧
      (∀ s ∈ Icc a b, w (point 0 s) = U s ∧ w (point h s) = V s) ∧
      (∀ t ∈ Icc 0 h,
        w (point t a) = shortGeodesic g hEnorm (U a) (V a) (Real.collaredTimeProfile h t) ∧
        w (point t b) = shortGeodesic g hEnorm (U b) (V b) (Real.collaredTimeProfile h t)) ∧
      (∀ s ∈ Icc a b,
        (∀ t ∈ Icc 0 (h / 4), w (point t s) = U s) ∧
        (∀ t ∈ Icc (3 * h / 4) h, w (point t s) = V s)) ∧
      IntegrableOn (fun s => d s ^ 2) (Icc a b) ∧
      ∃ hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q,
        IntegrableOn (weakEnergyDensity hw) Q ∧
        (∀ᵐ x ∂volume.restrict Q,
          ‖weakGradientColumn hw x 0‖ = |deriv (Real.collaredTimeProfile h) (x 0)| * d (x 1) ∧
          ‖weakGradientColumn hw x 1‖ ≤
            2 * ((1 - Real.collaredTimeProfile h (x 0)) * ‖deriv (fun s => e (U s)) (x 1)‖ +
              (Real.collaredTimeProfile h (x 0)) * ‖deriv (fun s => e (V s)) (x 1)‖) ∧
          weakEnergyDensity hw x ≤
          4 * ((1 - Real.collaredTimeProfile h (x 0)) * ‖deriv (fun s => e (U s)) (x 1)‖ ^ 2 +
            (Real.collaredTimeProfile h (x 0)) * ‖deriv (fun s => e (V s)) (x 1)‖ ^ 2) +
              (deriv (Real.collaredTimeProfile h) (x 0)) ^ 2 * d (x 1) ^ 2) ∧
        (∫ x in Q, weakEnergyDensity hw x) ≤
          2 * h * ((∫ s in Icc a b, ‖deriv (fun t => e (U t)) s‖ ^ 2) +
            ∫ s in Icc a b, ‖deriv (fun t => e (V t)) s‖ ^ 2) +
              (2 / h) * ∫ s in Icc a b, d s ^ 2 := by
  have hβ := Real.absolutelyContinuousOnInterval_collaredTimeProfile h 0 h
  have hdβ : MemLp (deriv (Real.collaredTimeProfile h)) 2
      (volume.restrict (Icc 0 h)) :=
    (Real.memLp_deriv_collaredTimeProfile hh 2).mono_measure Measure.restrict_le_self
  have hβzero : Real.collaredTimeProfile h 0 = 0 :=
    Real.collaredTimeProfile_eq_zero hh (by linarith)
  have hβone : Real.collaredTimeProfile h h = 1 :=
    Real.collaredTimeProfile_eq_one hh (by linarith)
  obtain ⟨hwc, hends, hsides, hD, hw, hi, hpoint, hbound⟩ :=
    exists_shortGeodesic_ac_rectangle_profile_energy
      hEnorm he hemb hK hρ hshort hinj hsec hab hh hβ hdβ
      (fun t _ => Real.collaredTimeProfile_mem h t) hβzero hβone hu hv hdu hdv hclose
  refine ⟨hwc, hends, hsides, ?_, hD, hw, hi, hpoint, ?_⟩
  · intro s hs
    constructor
    · intro t ht
      change shortGeodesic g hEnorm (U s) (V s) (Real.collaredTimeProfile h t) = U s
      rw [Real.collaredTimeProfile_eq_zero hh ht.2]
      exact shortGeodesic_zero g hEnorm (U s) (V s)
    · intro t ht
      change shortGeodesic g hEnorm (U s) (V s) (Real.collaredTimeProfile h t) = V s
      rw [Real.collaredTimeProfile_eq_one hh ht.1]
      exact shortGeodesic_one g hEnorm (ne_top_of_lt (hclose s hs))
  · rw [Real.integral_collaredTimeProfile hh,
      Real.integral_sq_deriv_collaredTimeProfile hh] at hbound
    convert hbound using 1
    ring


end DeGiorgi
end

end
end

section
section
noncomputable section
open Bundle Filter Function Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold Topology ContDiff ENNReal

namespace DeGiorgi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [CompactSpace N] [T2Space N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : N → Type _)]
variable [PseudoEMetricSpace N] [IsRiemannianManifold I N] [CompleteSpace N]
variable [IsContinuousRiemannianBundle E (TangentSpace I : N → Type _)]

variable [PreconnectedSpace N]

/-- A strict numerical energy-discrepancy condition constructs the actual
canonical target-valued rectangle with its intrinsic energy bound and all
four literal edge values. No pointwise shortness hypothesis is required. -/
theorem exists_shortGeodesic_ac_rectangle_energy_of_small_discrepancy
    {n : ℕ} {g : SmoothRiemannianMetric I N}
    (hEnorm : IsMetricNorm (I := I) g) {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : N,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : N) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    {U V : ℝ → N} {a b h ε : ℝ} (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun s => e (V s))) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a)
    (hsmall : 4 * ε * ((∫ q in Icc a b, ‖deriv (fun t => e (U t)) q‖ ^ 2) +
        ∫ q in Icc a b, ‖deriv (fun t => e (V t)) q‖ ^ 2) +
      2 * ε⁻¹ * (∫ q in Icc a b, (riemannianEDist I (U q) (V q)).toReal ^ 2) <
        ρ ^ 2) :
    let Qcl : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b}
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let w : EuclideanSpace ℝ (Fin 2) → N := fun x =>
      shortGeodesic g hEnorm (U (x 1)) (V (x 1)) (x 0 / h)
    let d : ℝ → ℝ := fun s => (riemannianEDist I (U s) (V s)).toReal
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s => WithLp.toLp 2 ![t, s]
    ContinuousOn w Qcl ∧
      (∀ s ∈ Icc a b, w (point 0 s) = U s ∧ w (point h s) = V s) ∧
      (∀ t ∈ Icc 0 h,
        w (point t a) = shortGeodesic g hEnorm (U a) (V a) (t / h) ∧
        w (point t b) = shortGeodesic g hEnorm (U b) (V b) (t / h)) ∧
      IntegrableOn (fun s => d s ^ 2) (Icc a b) ∧
      ∃ hw : ∀ j : Fin n, MemW1pWitness 2 (fun x => e (w x) j) Q,
        IntegrableOn (weakEnergyDensity hw) Q ∧
        (∀ᵐ x ∂volume.restrict Q,
          ‖weakGradientColumn hw x 0‖ = d (x 1) / h ∧
          ‖weakGradientColumn hw x 1‖ ≤
            2 * ((1 - x 0 / h) * ‖deriv (fun s => e (U s)) (x 1)‖ +
              (x 0 / h) * ‖deriv (fun s => e (V s)) (x 1)‖) ∧
          weakEnergyDensity hw x ≤
          4 * ((1 - x 0 / h) * ‖deriv (fun s => e (U s)) (x 1)‖ ^ 2 +
            (x 0 / h) * ‖deriv (fun s => e (V s)) (x 1)‖ ^ 2) +
              h⁻¹ ^ 2 * d (x 1) ^ 2) ∧
        (∫ x in Q, weakEnergyDensity hw x) ≤
          2 * h * ((∫ s in Icc a b, ‖deriv (fun t => e (U t)) s‖ ^ 2) +
            ∫ s in Icc a b, ‖deriv (fun t => e (V t)) s‖ ^ 2) +
              h⁻¹ * ∫ s in Icc a b, d s ^ 2 := by
  have hcloseOf := he.intrinsic_pairs_short_of_ac_energy hemb hu hv hdu hdv
    hε hεab hρ (by
      simpa only [riemannianEDistOf_eq_riemannianEDist g hEnorm] using hsmall)
  have hclose : ∀ s ∈ Icc a b,
      riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ := by
    simpa only [riemannianEDistOf_eq_riemannianEDist g hEnorm] using hcloseOf
  exact exists_shortGeodesic_ac_rectangle_energy
    hEnorm he hemb hK hρ hshort hinj hsec hab hh hu hv hdu hdv hclose

end DeGiorgi
end

end
end
