/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactRankOneJets

/-! # Uniform estimates near the scalar-one round cylindrical curvature operators -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- In an orthonormal horizontal frame the round cylinder of scalar one has
sectional matrix (1/2) uuᵀ for an unoriented unit axial vector u. -/
def normalizedCylinderSectionalMatrix (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (fun i => (1/2 : ℝ) * u i) (fun j => u j)

/-- All the scalar-one round-cylinder matrices, allowing every frame orientation. -/
def normalizedCylinderSectionalMatrices : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  normalizedCylinderSectionalMatrix '' Metric.sphere 0 1

theorem isCompact_normalizedCylinderSectionalMatrices :
    IsCompact normalizedCylinderSectionalMatrices := by
  apply (isCompact_sphere _ _).image
  apply continuous_matrix
  intro i j
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ i)).mul (PiLp.continuous_apply 2 _ j)

theorem normalizedCylinderSectionalMatrices_rank_one
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ normalizedCylinderSectionalMatrices) :
    A.rank = 1 := by
  obtain ⟨u,hu,rfl⟩ := hA
  have hu₁ : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hn : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! ha
    have he : u = 0 := by ext i; exact ha i
    simp [he] at hu₁
  obtain ⟨i,hi⟩ := hn
  let B := normalizedCylinderSectionalMatrix u
  let j : Fin 1 → Fin 3 := fun _ => i
  have hdet : (B.submatrix j j).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change (1/2 : ℝ) * u i * u i ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) hi) hi
  have hl := B.rank_submatrix_le j j
  rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_fin] at hl
  exact le_antisymm (Matrix.rank_vecMulVec_le _ _) hl

theorem normalizedCylinderSectionalMatrices_trace
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ normalizedCylinderSectionalMatrices) :
    A.trace = 1/2 := by
  obtain ⟨u,hu,rfl⟩ := hA
  have hu₁ : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hs := EuclideanSpace.real_norm_sq_eq u
  rw [hu₁,one_pow] at hs
  change ∑ i : Fin 3, (1/2 : ℝ) * u i * u i = 1/2
  simp_rw [mul_assoc,← sq]
  rw [← Finset.mul_sum,← hs,mul_one]

/-- One family of quantitative cutoffs works near all rotations of the
scalar-normalized cylindrical operator. No rate of approach to rank one is required. -/
theorem uniform_jets_near_normalized_cylinder
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ normalizedCylinderSectionalMatrices ⊆ U ∧
      ∃ F₀ : ℝ, 0 < F₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : ScalarSectionalFrame g f,
        F₀ ≤ f v.center → metricScalarAt g v.center / f v.center ≤ ρ →
          v.matrix ∈ U → SmallRankOneJets v J δ :=
  uniform_rank_one_jets_near_compact_family W hdim hzero κ hcompare hreg hexclude hvol hLu hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV normalizedCylinderSectionalMatrices
    isCompact_normalizedCylinderSectionalMatrices
    (fun _ hA => normalizedCylinderSectionalMatrices_rank_one hA)
    J hJ hδ

end RicciFlow.VolumeDichotomy
