/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPositiveInputs
import SpatialPrescribedHorizontal
import SpatialStepSolver
import SpatialClockData
import SpatialInteriorTransfer
import SpatialOriginPole
import SpatialChartExhaustion
import SpatialSliceMeans

/-! # Horizontal comparison on the supplied positive trajectory -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

/-- Use the exact compact equation, derive the disk inequalities on
the comparison open, and apply the estimate to the given path. -/
theorem spatial_positive_horizontal.{w} [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T β : ℝ) (v₀ : S → ℝ) :
    SpatialPositiveHorizontal.{_,_,_,_,_,_,w}
      p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T β
      v₀ := by
  unfold SpatialPositiveHorizontal
  intro m ε μ K f₀ top twice endTime cv₀ origin family center₀ symm₀ closed semi
    hj hi baseM baseX norm dim res hr hin him hd kh pos axes ha dense hp hw hW slope
    hf inj mk volume agree slices seeds ν prob inv data kk K₀ a₀ hk curv h₀ V _ _ _
    P₀ m₀ φ Q model init lim sol herm₀ form₀ strict start
  have stop : T < b := by linarith
  have hb := top.trans stop
  have : Nontrivial E := (Module.finrank_pos_iff_of_free ℂ E).mp (by omega)
  have : IsProper (baseℂ b₁) := (native_disc_marking_pointgrading b₁).2.2.2.2.1
  have : IsProper base := by rw [← baseX]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace base
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian base
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hn : Nonempty Ω := dense.nonempty.to_subtype
  obtain ⟨_, mid, classes, _⟩ := spatial_prescribed_classes p base b₀ b₁ j i pt Ω h P Y b
    baseM baseX hin hr him kh (top.trans stop) hn closed semi family
  have poles := spatial_from_strict Ω h P Y A χ b
    (spatial_pole_family Ω h P Y b (fun t ht => (classes t ht).2) mid) agree
  have agree₀ (x : Ω) (v : E) : P x.val ![v,J x.val v] = A x ![v,J x v] := by
    simpa using agree 0 ⟨le_rfl,hb⟩ x v
  have cp := spatial_chart_exhaustion Ω C A e h P center₀ symm₀ agree₀
    (spatial_origin_pole (p ≫ base) b₀ j pt Ω h P baseM hin hr him kh hn origin)
  have zeroPSD := spatial_chart_nonneg Ω C A e center₀ symm₀ (fun x v => by
    rw [← agree₀ x v]
    exact semi.2 x.val v)
  have ht₂ : 2 * T ∈ Ioo 0 b := ⟨by positivity,twice⟩
  have high := spatial_chart_nonneg Ω (C.atTime H (2 * T)) (A + (2 * T) • χ) e
    (slices _ ht₂).1 (slices _ ht₂).2.2.1 (fun x v => by
      rw [← agree _ ⟨ht₂.1.le,twice⟩ x v]
      exact (classes _ ⟨ht₂.1.le,twice⟩).2.2 x.val v)
  have modelData (s) (hs : s ∈ Ioo 0 b) :=
    spatial_model_open Ω (C.atTime H s) (L s) σ V _ _ (model s hs)
  have emb : Topology.IsOpenEmbedding C.inclusion := (modelData T ⟨top,stop⟩).1
  have cap : ∃ M : ℝ, ∀ x, |φ 0 x| ≤ M := by
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image cv₀.abs.continuousOn
    refine ⟨M,fun x => ?_⟩
    rw [show φ 0 x = v₀ (C.inclusion x) from congrFun init x]
    exact hM ⟨_,mem_univ _,rfl⟩
  obtain ⟨times,bound,conc,law⟩ := spatial_clock_data Ω A χ μ φ Q b β hb endTime sol poles lim cap
  have clT := classes T ⟨top.le,stop⟩
  have disks := (spatial_given_tests C H seeds ν L T emb.continuous prob inv clT.2.2 top data).1
  let F := fun t => (φ t : Ω → ℝ)
  let w := fun t x => deriv (fun s => F s x) t
  refine spatial_prescribed_horizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ
    b T v₀ top stop cv₀ family center₀ zeroPSD closed semi hj hi baseM baseX norm dim res
    hr hin him hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree ?_
    (spatial_step_solver h) emb.continuous seeds ν prob inv data kk K₀ a₀ hk curv h₀
    V P₀ m₀ F w Q model init lim times bound (Filter.Eventually.of_forall conc) high cp
    ?_ ?_ ?_ law start
  · intro t ht
    obtain ⟨center,cl,hm,reg,low⟩ := slices t ht
    exact ⟨center,cl,hm,spatial_interior_transfer Ω (C.atTime H t) (A + t • χ) e σ μ
      center ⟨emb.isInducing,(modelData t ht).2⟩ reg,low⟩
  · intro s hs
    obtain ⟨u,cu,rep⟩ := strict s hs
    obtain ⟨herm,form⟩ := sol.2.2.1 s ⟨hs.1,hs.2.trans_lt (stop.trans endTime)⟩
    exact ⟨u,cu,rep,fun y hy => (spatial_slice_means Ω (C.atTime H s) h (Q s)
      (P + s • Y) (P + T • Y) (A + s • χ) (φ s) u (L s) emb kh clT.1 (disks s)
      (agree s ⟨hs.1.le,hs.2.trans_lt stop⟩) herm form rep y hy).1⟩
  · intro y hy
    exact (spatial_slice_means Ω (C.atTime H 0) h (Q 0) (P + (0 : ℝ) • Y) (P + T • Y)
      (A + (0 : ℝ) • χ) (φ 0) v₀ (L 0) emb kh clT.1 (disks 0) (agree 0 ⟨le_rfl,hb⟩)
      herm₀ (by simpa using form₀) init y hy).2
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact ⟨herm₀,(φ 0).contMDiff,by simpa using form₀⟩
    obtain ⟨herm,form⟩ := sol.2.2.1 t ⟨h,ht.2.trans endTime⟩
    exact ⟨herm,(φ t).contMDiff,form⟩


end MMPCheck.Projective
end
