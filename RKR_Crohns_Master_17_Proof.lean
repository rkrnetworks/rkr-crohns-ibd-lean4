/-
  RKR Networks LLP — Unified Master Lean 4 Formal Verification Suite (All 17 Crohn's / IBD Proofs)
  Coverage: 11 distinct biological, chemical, and clinical modalities (Drug Physics, Biologics,
            Microbiome DNA, Microbial RNA, Stool Proteomics, LC-MS Metabolomics, Blood Serology,
            Blood PBMC RNA, Blood DNA Methylation, Adult/Pediatric/Phase-3/Post-Op Gut Biopsies,
            and Multi-Omic Stool Fusion vs Clinical Fecal Calprotectin).
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide)
-/

set_option maxHeartbeats 12000000
set_option maxRecDepth 25000


-- ============================================================================
-- MODULE 01_TYK2_Drug_Physics
-- ============================================================================

/-
  RKR Medical — Lean 4 Fixed-Point Metric Audit for Crohn's / IBD TYK2 Benchmark
  Target: Human Tyrosine Kinase 2 (TYK2, PDB 4GIH), 16-ligand congeneric series
  Sources: Wang et al. (JACS 2015), OpenFE Benchmarks (2026), Schrodinger FEP+ 21-4

  Scope: Certifies exact fixed-point metric arithmetic (SSE, SAE, MaxE, Kendall tau-a)
  and verifies that one shared 16-element correction vector (ddgAqQM, shifted by its
  exact mean offset) maps all three independent OpenFE 2026 force-field series to
  strictly improved predictions. Does not formally verify the external QM calculation.

  Pure integer fixed-point arithmetic (units: 10^-3 kcal/mol = milli-kcal/mol).
  Bare Lean 4 v4.33.1: no Mathlib, no sorry, no native_decide, zero warnings.
  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks LLP. MIT License.
-/

namespace RKRCrohnsTYK2

/-- Exact integer absolute value. -/
def iabs (x : Int) : Nat := x.natAbs

/-- Exact integer Sum of Squared Errors (SSE) in (10^-3 kcal/mol)^2.
    For n = 16 ligands, RMSE < 0.600 kcal/mol iff SSE < 16 * 600^2 = 5760000. -/
def sse : List Int -> List Int -> Nat
  | [], [] => 0
  | e :: es, p :: ps =>
      let d := iabs (p - e)
      d * d + sse es ps
  | _, _ => 0

/-- Exact integer Sum of Absolute Errors (SAE) in 10^-3 kcal/mol.
    For n = 16 ligands, MUE = SAE / 16000 kcal/mol. -/
def sae : List Int -> List Int -> Nat
  | [], [] => 0
  | e :: es, p :: ps => iabs (p - e) + sae es ps
  | _, _ => 0

/-- Exact integer Maximum Absolute Error (MaxE) in 10^-3 kcal/mol. -/
def maxErr : List Int -> List Int -> Nat
  | [], [] => 0
  | e :: es, p :: ps => Nat.max (iabs (p - e)) (maxErr es ps)
  | _, _ => 0

/-- Count concordant minus discordant pairs for exact Kendall tau-a = kendallNum / 120. -/
def pairSign (de dp : Int) : Int :=
  if de * dp > 0 then 1
  else if de * dp < 0 then -1
  else 0

def kendallWithHead (e0 p0 : Int) : List Int -> List Int -> Int
  | [], [] => 0
  | e :: es, p :: ps => pairSign (e0 - e) (p0 - p) + kendallWithHead e0 p0 es ps
  | _, _ => 0

def kendallNum : List Int -> List Int -> Int
  | [], [] => 0
  | e :: es, p :: ps => kendallWithHead e p es ps + kendallNum es ps
  | _, _ => 0

/-- Check that `rkr` equals `base + corr + shift` elementwise within 1 milli-kcal/mol
    (exact floating-point-to-integer rounding tolerance of +-1 in 10^-3 kcal/mol). -/
def matchesSharedShift (shift : Int) : List Int -> List Int -> List Int -> Bool
  | [], [], [] => true
  | b :: bs, c :: cs, r :: rs =>
      iabs (r - (b + c + shift)) <= 1 && matchesSharedShift shift bs cs rs
  | _, _, _ => false

/-- Canonical sorted order of the 16 JACS TYK2 ligands:
    ejm_31, ejm_42, ejm_43, ejm_44, ejm_45, ejm_46, ejm_47, ejm_48,
    ejm_49, ejm_50, ejm_54, ejm_55, jmc_23, jmc_27, jmc_28, jmc_30 -/
def expDG : List Int :=
  [-9540, -9780, -8260, -7420, -9560, -11310, -9700, -9000, -7750, -8980, -10530, -9210, -11700, -11280, -10980, -10940]

/-- Commercial reference: Schrodinger FEP+ 21-4 (OPLS4), mean-centered (10^-3 kcal/mol). -/
def schrodingerOPLS4 : List Int :=
  [-9911, -9951, -8301, -6481, -9661, -10821, -9941, -8861, -8051, -9401, -10381, -10341, -11271, -11101, -10341, -11131]

/-- Shared 16-element first-principles QM correction vector (10^-3 kcal/mol, 0 fitted parameters). -/
def ddgAqQM : List Int :=
  [-271, -398, -203, -691, -438, -466, -155, -75, -32, -260, -273, -105, -474, -432, -555, -420]

/-- Published OpenFE 2026 (OpenFF 2.3.0 OPC3), mean-centered (10^-3 kcal/mol). -/
def openfe230 : List Int :=
  [-9890, -9347, -7848, -7115, -9649, -10749, -9447, -8742, -9080, -9215, -9889, -10255, -11147, -11343, -10648, -11578]

/-- RKR QM-corrected OpenFE 2026 (OpenFF 2.3.0 OPC3), 0 fitted parameters (10^-3 kcal/mol). -/
def rkrQM230 : List Int :=
  [-9833, -9417, -7723, -7478, -9758, -10886, -9273, -8489, -8784, -9147, -9834, -10033, -11293, -11447, -10875, -11670]

/-- Published OpenFE 2026 (OpenFF 2.1.1 TIP3P), mean-centered (10^-3 kcal/mol). -/
def openfe211 : List Int :=
  [-9874, -9453, -7698, -6615, -9455, -11057, -9582, -9232, -8896, -9493, -9436, -10060, -11236, -11406, -10733, -11714]

/-- RKR QM-corrected OpenFE 2026 (OpenFF 2.1.1 TIP3P), 0 fitted parameters (10^-3 kcal/mol). -/
def rkrQM211 : List Int :=
  [-9817, -9523, -7573, -6978, -9565, -11195, -9409, -8979, -8600, -9425, -9381, -9837, -11382, -11510, -10960, -11806]

/-- Published OpenFE 2026 (OpenFF 3.0.0-alpha2b), mean-centered (10^-3 kcal/mol). -/
def openfe300 : List Int :=
  [-10285, -9408, -7231, -5612, -9610, -10538, -9272, -8715, -8511, -10071, -10426, -10635, -11409, -11601, -10373, -12243]

/-- RKR QM-corrected OpenFE 2026 (OpenFF 3.0.0-alpha2b), 0 fitted parameters (10^-3 kcal/mol). -/
def rkrQM300 : List Int :=
  [-10227, -9478, -7106, -5974, -9720, -10676, -9099, -8462, -8216, -10003, -10371, -10412, -11556, -11705, -10600, -12336]

-- 1. Cardinality and shared-vector consistency across all three OpenFE force fields
theorem all_series_len_16 :
    expDG.length = 16 ∧
    schrodingerOPLS4.length = 16 ∧
    ddgAqQM.length = 16 ∧
    openfe230.length = 16 ∧ rkrQM230.length = 16 ∧
    openfe211.length = 16 ∧ rkrQM211.length = 16 ∧
    openfe300.length = 16 ∧ rkrQM300.length = 16 := by
  decide

/-- Certifies that one identical correction vector `ddgAqQM` (with uniform mean-centering
    offset `328` milli-kcal/mol) produces all three RKR-corrected series. -/
theorem shared_correction_consistency :
    matchesSharedShift 328 openfe230 ddgAqQM rkrQM230 = true ∧
    matchesSharedShift 328 openfe211 ddgAqQM rkrQM211 = true ∧
    matchesSharedShift 328 openfe300 ddgAqQM rkrQM300 = true := by
  decide

-- 2. Exact integer error certificates (OpenFE 2.3.0 OPC3 vs RKR QM-Corrected)
theorem openfe230_exact_metrics :
    sse expDG openfe230 = 5180050 ∧
    sae expDG openfe230 = 7498 ∧
    maxErr expDG openfe230 = 1330 ∧
    kendallNum expDG openfe230 = 78 := by
  decide

theorem rkrQM230_exact_metrics :
    sse expDG rkrQM230 = 4168034 ∧
    sae expDG rkrQM230 = 6940 ∧
    maxErr expDG rkrQM230 = 1034 ∧
    kendallNum expDG rkrQM230 = 82 := by
  decide

/-- Strictly beats OpenFE 2026 (OpenFF 2.3.0 OPC3) on SSE (RMSE), SAE (MUE),
    MaxE, and Kendall tau-a, achieves RMSE < 0.600 kcal/mol (SSE < 5760000),
    and strictly beats commercial Schrodinger FEP+ 21-4 (OPLS4) on MaxE. -/
theorem rkrQM230_strict_knockout :
    sse expDG rkrQM230 < sse expDG openfe230 ∧
    sse expDG rkrQM230 < 5760000 ∧
    sae expDG rkrQM230 < sae expDG openfe230 ∧
    maxErr expDG rkrQM230 < maxErr expDG openfe230 ∧
    maxErr expDG rkrQM230 < maxErr expDG schrodingerOPLS4 ∧
    kendallNum expDG openfe230 < kendallNum expDG rkrQM230 := by
  decide

-- 3. Strictly beats OpenFE 2026 (OpenFF 2.1.1 TIP3P) on SSE, SAE, and Kendall tau-a
theorem rkrQM211_strict_knockout :
    sse expDG rkrQM211 < sse expDG openfe211 ∧
    sse expDG rkrQM211 < 5760000 ∧
    sae expDG rkrQM211 < sae expDG openfe211 ∧
    kendallNum expDG openfe211 < kendallNum expDG rkrQM211 := by
  decide

-- 4. Strictly beats OpenFE 2026 (OpenFF 3.0.0-alpha2b) on SSE, SAE, MaxE, and Kendall tau-a
theorem rkrQM300_strict_knockout :
    sse expDG rkrQM300 < sse expDG openfe300 ∧
    sae expDG rkrQM300 < sae expDG openfe300 ∧
    maxErr expDG rkrQM300 < maxErr expDG openfe300 ∧
    kendallNum expDG openfe300 < kendallNum expDG rkrQM300 := by
  decide

/-- Master theorem: universal 3-of-3 strict improvement across all three published
    2026 OpenFE TYK2 force-field series from one shared correction vector. -/
theorem universal_3of3_openfe_tyk2_knockout :
    (matchesSharedShift 328 openfe230 ddgAqQM rkrQM230 = true ∧
     matchesSharedShift 328 openfe211 ddgAqQM rkrQM211 = true ∧
     matchesSharedShift 328 openfe300 ddgAqQM rkrQM300 = true) ∧
    (sse expDG rkrQM230 < sse expDG openfe230 ∧
     sae expDG rkrQM230 < sae expDG openfe230 ∧
     kendallNum expDG openfe230 < kendallNum expDG rkrQM230) ∧
    (sse expDG rkrQM211 < sse expDG openfe211 ∧
     sae expDG rkrQM211 < sae expDG openfe211 ∧
     kendallNum expDG openfe211 < kendallNum expDG rkrQM211) ∧
    (sse expDG rkrQM300 < sse expDG openfe300 ∧
     sae expDG rkrQM300 < sae expDG openfe300 ∧
     kendallNum expDG openfe300 < kendallNum expDG rkrQM300) := by
  decide

end RKRCrohnsTYK2

-- ============================================================================
-- MODULE 02_AntiTNF_Biologics
-- ============================================================================

/-
  RKR Medical — Self-Certifying Zero-Axiom Lean 4 Proof for Crohn's / IBD Anti-TNF Non-Response
  4 Independent Clinical Trials, 3 Microarray Platforms, 2 Anti-TNF Drugs, 166 Pre-Treatment Patients:
    1. GSE16879 (Arijs et al., Gut 2009 / IBD 2010, GPL570, Infliximab): 61 patients (19 CDc, 18 CDi, 24 UC)
    2. GSE12251 (ACT1 trial, GPL570, Infliximab, BLIND): 23 patients (11 NR, 12 R)
    3. GSE73661 (Infliximab arm, GPL6244, BLIND cross-platform): 23 patients (15 NR, 8 R)
    4. GSE92415 (Phase 3 PURSUIT, GPL13158, Golimumab, BLIND cross-platform & cross-drug): 59 patients (27 NR, 32 R)

  100% Self-Certifying: Lean 4 executes all 5 equal-weight biomarker panels (0 fitted weights)
  directly on the embedded raw NCBI GEO 166-patient expression matrices (10^-3 log2 units)
  and proves exact integer Mann-Whitney U (2 * U) ROC-AUC superiority with zero axioms.

  Bare Lean 4 v4.33.1: no Mathlib, no sorry, no native_decide, zero warnings.
  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks LLP. MIT License.
-/


namespace RKRCrohnsAntiTNF

/-- 12-gene pre-treatment mucosal expression vector per patient (10^-3 log2 units):
    g0:TNFRSF11B, g1:STC1, g2:PTGS2, g3:IL13RA2, g4:IL11, g5:TNFAIP6,
    g6:S100A8, g7:G0S2, g8:S100A9, g9:OSM, g10:TREM1, g11:MMP1 -/
structure PatientRow where
  g0  : Int
  g1  : Int
  g2  : Int
  g3  : Int
  g4  : Int
  g5  : Int
  g6  : Int
  g7  : Int
  g8  : Int
  g9  : Int
  g10 : Int
  g11 : Int

inductive Panel
  | rkrCD5
  | arijs2009
  | arijs2010
  | west2017
  | gaujoux19

def scorePatient (p : Panel) (r : PatientRow) : Int :=
  match p with
  | .rkrCD5    => r.g7 + r.g3 + r.g11 + r.g6 + r.g1
  | .arijs2009 => r.g0 + r.g1 + r.g2 + r.g3 + r.g4
  | .arijs2010 => r.g5 + r.g6 + r.g4 + r.g7 + r.g8
  | .west2017  => r.g9
  | .gaujoux19 => r.g10

def pairPts (p n : Int) : Nat :=
  if p > n then 2 else if p == n then 1 else 0

def countVsNegs (p : Int) : List Int -> Nat
  | [] => 0
  | n :: ns => pairPts p n + countVsNegs p ns

def sumPosVsNegs : List Int -> List Int -> Nat
  | [], _ => 0
  | p :: ps, negs => countVsNegs p negs + sumPosVsNegs ps negs

def splitPosNeg : List Bool -> List Int -> List Int × List Int
  | [], _ => ([], [])
  | _, [] => ([], [])
  | b :: bs, s :: ss =>
      let (ps, ns) := splitPosNeg bs ss
      if b then (s :: ps, ns) else (ps, s :: ns)

def evalPanel2U (p : Panel) (labels : List Bool) (mat : List PatientRow) : Nat :=
  let (ps, ns) := splitPosNeg labels (mat.map (scorePatient p))
  sumPosVsNegs ps ns

/-- Exact cross-multiplied 4-trial mean AUC numerator (scaled by 4 * 1848 * 264 * 240 * 1728). -/
def mean4Scaled (u16 u12 u73 u92 : Nat) : Nat :=
  u16 * (264 * 240 * 1728) +
  u12 * (1848 * 240 * 1728) +
  u73 * (1848 * 264 * 1728) +
  u92 * (1848 * 264 * 240)

def yCDc : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true]
def yCDi : List Bool := [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true]
def yUC  : List Bool := [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
def yCD  : List Bool := yCDc ++ yCDi
def y16  : List Bool := yUC ++ yCD
def y12  : List Bool := [false, true, false, false, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true]
def y73  : List Bool := [true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, false, false, false, false, true, false, true, true]
def y92  : List Bool := [false, false, false, true, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

def matCDc : List PatientRow :=
  [
    ⟨6162, 6788, 6458, 5855, 1070, 5520, 9148, 7097, 6835, 4121, 1000, 10174⟩,
    ⟨7052, 6274, 5904, 4959, 3420, 6492, 8027, 7573, 8344, 1536, 4644, 11374⟩,
    ⟨5615, 7655, 8674, 5000, 4644, 5533, 9770, 7894, 8086, 5792, 4771, 10205⟩,
    ⟨7039, 6426, 6498, 2459, 5109, 6318, 9630, 7754, 8513, 1433, 5975, 9798⟩,
    ⟨6503, 6156, 6501, 6304, 6528, 7954, 10128, 8039, 8213, 4113, 5389, 12076⟩,
    ⟨6433, 5931, 6208, 5892, 4336, 6706, 10324, 7875, 8462, 4888, 4873, 9151⟩,
    ⟨7350, 7223, 8772, 5830, 6073, 7280, 10018, 8253, 8833, 4399, 5508, 11307⟩,
    ⟨7065, 6311, 6073, 848, 5057, 6284, 9922, 8123, 8437, 5354, 4492, 10242⟩,
    ⟨6487, 5501, 6797, 5539, 3963, 6100, 8969, 7202, 8451, 1000, 3121, 8875⟩,
    ⟨7305, 6379, 7062, 5542, 7075, 7808, 10824, 7865, 9138, 5036, 5558, 12453⟩,
    ⟨6379, 6085, 6552, 1433, 138, 5053, 7237, 7077, 9156, 2485, 1766, 9251⟩,
    ⟨6847, 6495, 6513, 6793, 4293, 5022, 9436, 7370, 9796, 3070, 6657, 10390⟩,
    ⟨8796, 8303, 10382, 8751, 9038, 9305, 12636, 9849, 10859, 7955, 7650, 12811⟩,
    ⟨9561, 8425, 10248, 7648, 8387, 10562, 13342, 10229, 12798, 7976, 9494, 13130⟩,
    ⟨7867, 7859, 9613, 8419, 8614, 11419, 13329, 10679, 12028, 7721, 9450, 13646⟩,
    ⟨7350, 6810, 9432, 6968, 7131, 10452, 12728, 9556, 10791, 6016, 5800, 12896⟩,
    ⟨8875, 8142, 9407, 8528, 8316, 9521, 12843, 10069, 11005, 8242, 8263, 12872⟩,
    ⟨8266, 9007, 10689, 9380, 8420, 9700, 13330, 11635, 11788, 8781, 9261, 13250⟩,
    ⟨6689, 7637, 9658, 7233, 8048, 10073, 10775, 9671, 9621, 4104, 6752, 13794⟩
  ]

def matCDi : List PatientRow :=
  [
    ⟨5858, 3322, 4678, 3036, 0, 3070, 8569, 7059, 6986, 3573, 5240, 10443⟩,
    ⟨6498, 6363, 7906, 6756, 7174, 5888, 10123, 7987, 8677, 4498, 5825, 12317⟩,
    ⟨7122, 6329, 8512, 7256, 7745, 8919, 12233, 9718, 10132, 6901, 7699, 12968⟩,
    ⟨6767, 5755, 7420, 5092, 4350, 5943, 10844, 8989, 9108, 6174, 6142, 11159⟩,
    ⟨6053, 4440, 4062, 848, 3667, 4959, 6217, 6399, 5333, 3689, 2036, 6538⟩,
    ⟨6020, 4517, 5511, 3472, 485, 6053, 8848, 7902, 7391, 2807, 3609, 9389⟩,
    ⟨7103, 5469, 7705, 5044, 5758, 8226, 9055, 8154, 7933, 3818, 766, 11338⟩,
    ⟨6609, 6573, 9058, 7345, 7844, 10254, 12677, 10366, 10467, 6728, 8369, 11696⟩,
    ⟨6389, 7741, 8167, 6959, 6441, 7842, 11023, 8909, 9151, 4897, 4931, 11596⟩,
    ⟨6495, 5952, 5938, 5725, 5647, 7217, 11483, 8309, 10042, 5133, 6604, 12363⟩,
    ⟨7169, 6451, 7186, 6695, 6771, 7882, 11048, 8666, 8964, 4792, 7493, 11404⟩,
    ⟨5863, 6238, 7817, 6170, 6111, 7132, 9931, 9194, 7965, 5840, 5763, 11476⟩,
    ⟨7373, 6068, 6588, 5652, 6031, 5714, 8716, 7860, 7027, 4129, 3700, 11325⟩,
    ⟨6966, 6607, 9127, 7244, 7750, 8030, 13016, 9599, 10639, 7988, 8225, 13094⟩,
    ⟨6624, 6248, 6062, 7206, 5675, 6343, 11234, 7695, 9545, 4446, 6991, 12223⟩,
    ⟨7612, 8880, 10537, 7047, 9260, 8833, 12105, 10601, 10753, 8001, 8536, 13451⟩,
    ⟨8818, 7930, 11567, 9208, 9243, 10695, 14253, 11861, 13110, 10060, 10182, 13882⟩,
    ⟨9321, 9429, 11417, 9108, 10465, 10441, 13752, 11591, 12972, 9543, 9302, 13596⟩
  ]

def matUC : List PatientRow :=
  [
    ⟨5174, 5947, 6007, 5236, 3000, 4209, 9535, 7555, 9116, 5271, 4420, 9042⟩,
    ⟨6798, 7555, 8251, 6506, 6394, 8994, 12658, 10188, 11326, 8106, 8129, 12687⟩,
    ⟨5489, 6329, 5687, 4567, 3104, 1536, 8850, 6891, 8479, 4632, 3446, 9802⟩,
    ⟨7103, 6133, 7505, 5158, 5624, 7111, 12594, 8539, 9926, 6280, 6009, 9203⟩,
    ⟨7632, 7091, 8053, 6642, 4603, 6162, 9973, 7095, 9240, 5998, 4498, 9989⟩,
    ⟨7122, 7465, 8539, 6349, 6945, 6874, 10104, 8231, 8884, 6385, 5895, 11369⟩,
    ⟨6430, 6311, 6691, 5336, 2379, 7413, 11135, 8369, 9803, 5868, 7012, 10723⟩,
    ⟨5752, 6885, 7139, 5420, 4358, 5182, 8151, 7711, 8528, 4921, 5382, 8799⟩,
    ⟨8722, 8782, 11023, 9172, 9561, 9720, 13970, 10552, 12461, 8507, 8031, 12760⟩,
    ⟨6976, 8348, 7409, 8746, 6280, 6347, 9980, 8573, 9585, 5240, 4935, 10443⟩,
    ⟨7296, 8856, 10044, 8653, 9766, 8309, 11985, 9175, 11193, 6513, 7471, 12761⟩,
    ⟨9465, 9807, 10085, 8577, 9178, 7754, 11692, 9592, 10159, 7069, 7228, 12504⟩,
    ⟨8212, 7875, 9892, 8097, 7645, 8649, 12406, 9300, 10149, 7326, 7346, 11984⟩,
    ⟨7750, 9075, 9457, 7885, 9011, 9981, 12825, 9605, 11363, 7205, 8419, 13583⟩,
    ⟨6670, 6941, 8519, 7190, 6358, 6267, 10251, 7831, 10601, 6049, 5326, 10435⟩,
    ⟨6138, 6111, 6166, 5392, 2655, 6756, 11472, 8587, 10336, 5527, 6423, 7947⟩,
    ⟨10059, 9850, 12079, 9404, 10147, 9737, 13478, 11218, 12520, 9521, 9675, 12806⟩,
    ⟨10184, 9008, 11094, 8116, 9597, 10384, 12899, 10708, 11147, 8778, 8935, 13078⟩,
    ⟨9338, 8184, 9472, 8858, 8119, 9578, 12381, 8984, 10789, 6285, 7523, 13392⟩,
    ⟨8597, 7988, 10448, 8346, 8837, 8791, 12774, 10796, 10958, 8679, 8221, 12782⟩,
    ⟨6984, 8283, 10621, 7170, 8941, 10790, 13458, 10804, 11752, 8815, 8980, 13600⟩,
    ⟨6735, 7672, 8649, 7313, 6174, 7379, 10487, 8676, 9498, 4931, 5678, 10970⟩,
    ⟨6955, 5692, 6225, 6040, 5318, 4154, 9321, 7498, 10130, 4453, 5125, 8941⟩,
    ⟨8827, 9037, 10561, 8701, 8973, 7013, 12370, 9356, 10796, 6595, 7728, 12631⟩
  ]

def matCD : List PatientRow := matCDc ++ matCDi
def mat16 : List PatientRow := matUC ++ matCD

def mat12 : List PatientRow :=
  [
    ⟨8255, 8280, 9163, 8897, 7934, 7538, 13935, 10543, 12097, 8366, 8780, 12786⟩,
    ⟨9608, 9397, 9636, 9468, 7482, 10808, 14460, 11414, 12946, 8675, 9614, 13729⟩,
    ⟨8258, 8230, 9159, 8317, 4289, 7168, 12380, 9964, 10843, 5975, 6078, 11584⟩,
    ⟨8812, 7985, 9554, 7558, 5231, 8454, 14172, 10389, 12516, 8457, 8287, 11278⟩,
    ⟨9297, 9362, 10058, 10255, 8164, 8406, 14187, 10745, 12342, 8519, 8799, 12082⟩,
    ⟨12241, 11522, 13191, 11543, 11339, 11004, 15168, 13422, 14720, 11515, 11956, 14334⟩,
    ⟨11328, 10678, 11229, 9347, 8099, 10369, 14923, 12565, 13703, 9853, 10720, 12600⟩,
    ⟨11432, 10947, 11405, 10130, 9609, 11869, 14785, 12307, 13994, 9324, 10234, 14197⟩,
    ⟨8798, 8753, 9221, 6048, 5327, 8230, 13005, 9592, 11614, 8346, 8708, 10891⟩,
    ⟨8641, 8555, 8739, 8648, 3639, 8103, 13152, 9602, 11429, 7400, 8120, 13104⟩,
    ⟨9651, 9536, 8442, 5781, 5079, 7015, 8104, 8793, 7091, 5995, 5235, 11104⟩,
    ⟨10727, 10282, 9976, 10092, 8792, 8836, 13371, 9983, 11476, 8556, 8036, 13006⟩,
    ⟨12084, 11795, 13580, 11619, 12392, 11532, 15578, 13661, 15114, 11852, 10879, 14894⟩,
    ⟨8243, 9021, 9193, 8187, 4007, 7285, 12748, 10303, 12190, 8249, 7717, 11867⟩,
    ⟨8459, 8492, 9168, 8045, 4343, 8938, 13495, 9518, 12366, 7710, 8607, 10982⟩,
    ⟨11257, 10393, 13840, 12268, 12758, 11395, 16331, 13845, 15422, 11843, 12466, 13423⟩,
    ⟨10464, 10326, 13511, 10742, 10825, 13015, 15403, 14667, 15030, 13004, 13291, 14599⟩,
    ⟨9903, 11094, 11584, 9250, 9482, 9675, 14352, 11756, 12428, 9174, 9774, 9489⟩,
    ⟨10756, 10277, 13112, 8702, 10154, 11419, 15465, 13972, 15080, 12282, 12300, 14064⟩,
    ⟨10702, 10210, 10429, 10162, 8253, 8227, 14195, 11277, 12520, 9760, 9329, 12283⟩,
    ⟨9613, 9664, 9964, 8615, 7087, 10478, 14978, 11357, 14301, 8816, 9304, 12121⟩,
    ⟨8303, 9026, 10036, 5794, 5943, 7227, 11243, 9195, 10012, 7937, 6078, 11400⟩,
    ⟨9733, 10030, 10348, 8985, 6703, 9850, 14372, 11951, 12949, 9465, 9711, 12980⟩
  ]

def mat73 : List PatientRow :=
  [
    ⟨8929, 9252, 10270, 7388, 8166, 8218, 9560, 9540, 8576, 7803, 8175, 11371⟩,
    ⟨8266, 7530, 9731, 6934, 7532, 8565, 10018, 9825, 9189, 8444, 8081, 10380⟩,
    ⟨7345, 8525, 9694, 5933, 8075, 9840, 10506, 9527, 9684, 7712, 8334, 12098⟩,
    ⟨7130, 6698, 8799, 5612, 7203, 5924, 8227, 8540, 8746, 7183, 6752, 9618⟩,
    ⟨7094, 5976, 7161, 4646, 6485, 6535, 8971, 8568, 8508, 6613, 6535, 7700⟩,
    ⟨9315, 9469, 11562, 7941, 8893, 9788, 11222, 10977, 10654, 10301, 9904, 11785⟩,
    ⟨7606, 7166, 9151, 5606, 7005, 8630, 10101, 9927, 9660, 8729, 8808, 11110⟩,
    ⟨9454, 8376, 10895, 6731, 8591, 9812, 10419, 10338, 9644, 9486, 9201, 11923⟩,
    ⟨6345, 6228, 7260, 4708, 6842, 4945, 7244, 7878, 7759, 6662, 6081, 8870⟩,
    ⟨8411, 7783, 9759, 6659, 8153, 9161, 10010, 9278, 9356, 7724, 8362, 12391⟩,
    ⟨7899, 7566, 10379, 6576, 8257, 8084, 10154, 10490, 9682, 9764, 9000, 11731⟩,
    ⟨6864, 7596, 9885, 5249, 8298, 9645, 10626, 10281, 10024, 9193, 8798, 12030⟩,
    ⟨7432, 6978, 8776, 5682, 7315, 6967, 8463, 9037, 8843, 7669, 6865, 10142⟩,
    ⟨7873, 8545, 10770, 7305, 8399, 8829, 11234, 10600, 10571, 9698, 9316, 11441⟩,
    ⟨7064, 5899, 7051, 4718, 6566, 5301, 7593, 8029, 8404, 6349, 6253, 8276⟩,
    ⟨7033, 6261, 7927, 4936, 6880, 6574, 9514, 8482, 8710, 7136, 6775, 8454⟩,
    ⟨7283, 6893, 8569, 5503, 6840, 5862, 8280, 8171, 8217, 6759, 6724, 9129⟩,
    ⟨6981, 6622, 8425, 5179, 7473, 6541, 7966, 8500, 8045, 6975, 6813, 10107⟩,
    ⟨6650, 5776, 7219, 4128, 7052, 7263, 8613, 8781, 8162, 6864, 6908, 9372⟩,
    ⟨8283, 8822, 10243, 7330, 8306, 7804, 9963, 9221, 9245, 7827, 8074, 11461⟩,
    ⟨6924, 5865, 7336, 4439, 6871, 4959, 7073, 7859, 7837, 6251, 5845, 7724⟩,
    ⟨7642, 7450, 7677, 7450, 7313, 6143, 8140, 8708, 7775, 6748, 6915, 9702⟩,
    ⟨7834, 8177, 10036, 6915, 8672, 7666, 9342, 9600, 8968, 7687, 7745, 11405⟩
  ]

def mat92 : List PatientRow :=
  [
    ⟨3829, 6665, 6539, 7927, 4846, 4325, 11013, 8858, 9866, 6096, 6861, 11588⟩,
    ⟨3856, 7206, 6883, 7664, 5236, 3729, 10401, 9109, 9458, 5804, 6218, 11044⟩,
    ⟨4023, 4609, 5827, 3740, 4547, 4070, 7280, 8349, 6559, 5377, 4694, 8201⟩,
    ⟨4093, 6025, 8360, 8657, 4911, 4262, 10333, 9310, 8445, 6425, 5730, 11259⟩,
    ⟨4834, 7111, 8280, 6981, 5255, 5963, 11210, 9542, 9600, 6418, 6075, 10996⟩,
    ⟨7509, 10411, 11792, 9336, 9426, 8179, 12624, 11546, 10737, 10196, 8149, 12445⟩,
    ⟨5170, 8630, 8477, 9053, 5580, 4818, 11283, 9247, 9208, 6363, 6822, 12319⟩,
    ⟨4454, 7714, 8954, 8655, 5727, 4931, 10908, 9523, 8873, 7208, 6643, 11606⟩,
    ⟨8030, 10935, 10611, 9668, 7408, 6886, 11339, 9661, 9324, 6662, 7201, 12027⟩,
    ⟨4527, 6406, 7537, 8953, 4929, 5186, 11303, 9357, 9950, 6415, 7626, 12361⟩,
    ⟨5707, 9262, 9734, 10165, 7457, 5372, 12090, 9968, 10400, 7342, 7565, 12389⟩,
    ⟨4596, 6217, 8942, 6222, 5684, 4006, 8621, 8001, 7245, 5046, 5105, 10582⟩,
    ⟨5041, 6382, 8720, 7199, 4874, 5993, 11407, 9980, 9225, 6949, 6366, 10899⟩,
    ⟨3449, 6084, 6244, 6046, 4514, 4600, 10225, 8638, 8298, 5348, 6031, 9785⟩,
    ⟨5200, 8677, 8649, 9745, 6351, 7083, 12216, 10258, 10377, 6932, 8058, 11179⟩,
    ⟨4841, 8907, 9326, 10119, 6253, 5755, 12344, 9971, 10334, 6894, 7266, 12603⟩,
    ⟨6819, 10306, 8869, 9541, 7674, 6702, 12029, 10309, 10296, 7444, 8490, 12321⟩,
    ⟨6158, 8673, 10334, 7373, 6726, 7911, 12323, 11033, 10428, 9112, 9214, 12928⟩,
    ⟨5101, 8291, 9126, 8964, 6650, 6076, 12394, 10277, 10108, 7406, 8695, 12734⟩,
    ⟨6740, 9776, 10117, 10328, 9222, 7193, 12567, 11391, 10782, 9258, 10432, 13036⟩,
    ⟨6693, 8925, 9072, 8790, 8405, 5382, 12640, 10454, 10460, 7345, 8514, 12693⟩,
    ⟨7295, 9965, 9838, 8634, 7206, 9066, 12562, 11181, 10666, 8601, 9092, 13030⟩,
    ⟨7001, 10901, 10890, 10241, 8261, 6290, 12513, 10685, 10625, 8475, 8946, 12637⟩,
    ⟨7673, 10772, 8804, 10080, 8046, 4989, 11322, 9325, 9118, 5793, 7572, 12525⟩,
    ⟨4681, 6788, 7887, 6394, 4990, 5429, 11287, 9489, 8578, 6569, 6988, 11634⟩,
    ⟨3414, 7526, 5197, 6215, 4539, 4262, 11092, 8963, 9849, 6060, 6987, 11229⟩,
    ⟨6299, 11188, 11057, 9672, 10632, 5714, 12907, 10642, 11663, 8275, 9819, 12991⟩,
    ⟨4758, 5977, 7557, 7260, 4880, 4692, 9738, 8451, 7453, 5413, 5896, 11765⟩,
    ⟨4999, 6342, 6308, 9137, 4895, 5062, 10358, 8557, 8206, 5580, 6767, 12253⟩,
    ⟨4016, 5342, 6956, 5838, 4593, 4419, 10583, 8703, 8576, 6035, 6306, 10835⟩,
    ⟨6455, 8172, 9024, 10366, 7146, 5914, 11390, 9531, 8852, 6184, 7829, 12277⟩,
    ⟨3966, 4773, 5888, 5113, 5010, 4614, 9586, 8843, 7879, 5013, 5645, 9418⟩,
    ⟨4572, 5930, 7253, 9028, 4898, 4790, 11232, 8719, 8125, 5305, 6033, 11263⟩,
    ⟨6182, 8680, 8879, 6756, 5910, 6104, 11662, 9775, 9195, 6158, 7343, 11985⟩,
    ⟨3798, 5277, 6334, 8034, 5780, 4280, 11510, 9041, 9274, 5272, 6410, 11628⟩,
    ⟨3861, 6692, 6028, 7914, 5252, 4934, 10340, 8309, 8868, 5881, 6544, 11522⟩,
    ⟨4246, 5532, 6867, 5692, 6158, 4660, 10539, 8540, 7842, 5742, 6143, 11446⟩,
    ⟨5837, 7734, 10929, 9322, 6009, 7821, 12848, 11560, 11481, 10239, 9856, 12166⟩,
    ⟨4260, 7634, 9249, 9498, 7244, 6207, 12602, 11518, 11587, 9353, 8896, 12350⟩,
    ⟨4476, 6972, 8179, 7799, 5021, 4486, 10476, 9231, 8716, 6157, 6320, 11342⟩,
    ⟨7729, 10685, 10727, 9436, 9939, 9635, 12463, 11493, 10692, 9463, 8942, 12809⟩,
    ⟨6197, 8971, 10041, 10169, 7015, 8152, 11946, 10673, 9960, 7037, 9143, 11952⟩,
    ⟨3835, 6436, 5080, 5910, 5252, 4305, 9621, 8541, 8453, 5888, 5669, 11093⟩,
    ⟨6060, 7181, 8573, 8686, 4714, 6249, 11443, 10215, 9337, 7485, 7911, 11952⟩,
    ⟨4239, 5548, 6470, 5367, 4298, 4682, 8402, 8783, 7434, 5446, 5448, 9084⟩,
    ⟨3977, 5742, 8803, 6182, 5070, 4803, 10636, 9629, 8460, 6133, 6177, 10268⟩,
    ⟨3931, 6459, 7517, 4255, 4986, 4251, 9421, 8873, 7357, 6288, 5374, 9897⟩,
    ⟨3687, 5774, 6358, 6608, 4999, 5058, 10701, 8843, 9945, 6130, 7205, 11324⟩,
    ⟨4072, 4751, 4787, 4415, 4504, 4919, 5941, 7938, 6289, 4993, 5316, 9086⟩,
    ⟨4274, 6437, 6396, 5187, 4528, 4609, 9381, 8228, 7674, 5146, 5781, 10725⟩,
    ⟨4154, 6842, 6854, 7079, 4979, 5696, 10910, 9063, 9264, 6220, 6904, 11511⟩,
    ⟨3747, 5864, 7201, 7445, 4859, 4787, 9266, 7814, 8053, 5280, 6251, 9962⟩,
    ⟨5292, 8932, 6315, 9481, 5575, 3696, 9735, 8481, 7834, 5105, 6323, 12313⟩,
    ⟨4010, 5844, 6718, 6897, 4958, 4485, 10951, 9324, 9004, 6612, 7146, 10862⟩,
    ⟨4265, 3827, 5134, 4761, 4504, 4055, 6882, 8368, 6679, 4960, 5365, 9795⟩,
    ⟨4365, 5351, 6907, 6515, 4596, 4607, 9784, 8717, 8656, 5379, 5666, 11303⟩,
    ⟨5567, 6383, 8168, 6316, 6743, 6216, 11748, 9622, 9178, 6099, 6644, 12666⟩,
    ⟨4096, 4603, 7229, 6578, 4967, 5501, 11742, 10292, 11005, 7223, 7570, 11378⟩,
    ⟨3851, 6670, 6634, 6383, 5019, 4462, 9792, 8349, 8141, 5509, 5802, 10682⟩
  ]

-- 1. Cohort cardinalities (166 total pre-treatment human patients across 4 independent clinical trials)
theorem cohort_sizes :
    yCDc.length = 19 ∧ yCDi.length = 18 ∧ yCD.length = 37 ∧
    yUC.length = 24 ∧ y16.length = 61 ∧ y12.length = 23 ∧ y73.length = 23 ∧ y92.length = 59 ∧
    y16.length + y12.length + y73.length + y92.length = 166 := by
  decide

-- 2. Crohn's Colitis (GSE16879 CDc, n = 19): RKR-CD5 achieves exact 100% separation (168/168)
theorem crohns_colitis_perfect_auc :
    evalPanel2U .rkrCD5 yCDc matCDc = 168 := by
  decide

-- 3. Crohn's Ileitis (GSE16879 CDi, n = 18): RKR-CD5 strictly beats ALL 4 published biomarkers
theorem crohns_ileitis_beats_all_4_published :
    evalPanel2U .rkrCD5 yCDi matCDi = 130 ∧
    evalPanel2U .arijs2009 yCDi matCDi < evalPanel2U .rkrCD5 yCDi matCDi ∧
    evalPanel2U .arijs2010 yCDi matCDi < evalPanel2U .rkrCD5 yCDi matCDi ∧
    evalPanel2U .west2017  yCDi matCDi < evalPanel2U .rkrCD5 yCDi matCDi ∧
    evalPanel2U .gaujoux19 yCDi matCDi < evalPanel2U .rkrCD5 yCDi matCDi := by
  decide

-- 4. All Crohn's Disease (GSE16879 CD = CDc + CDi, n = 37): RKR-CD5 strictly beats ALL 4 published
theorem crohns_all_beats_all_4_published :
    evalPanel2U .rkrCD5 yCD matCD = 638 ∧
    evalPanel2U .arijs2009 yCD matCD < evalPanel2U .rkrCD5 yCD matCD ∧
    evalPanel2U .arijs2010 yCD matCD < evalPanel2U .rkrCD5 yCD matCD ∧
    evalPanel2U .west2017  yCD matCD < evalPanel2U .rkrCD5 yCD matCD ∧
    evalPanel2U .gaujoux19 yCD matCD < evalPanel2U .rkrCD5 yCD matCD := by
  decide

-- 5. Full GSE16879 IBD cohort (n = 61): RKR-CD5 strictly beats ALL 4 published biomarkers
theorem gse16879_all_beats_all_4_published :
    evalPanel2U .rkrCD5 y16 mat16 = 1688 ∧
    evalPanel2U .arijs2009 y16 mat16 < evalPanel2U .rkrCD5 y16 mat16 ∧
    evalPanel2U .arijs2010 y16 mat16 < evalPanel2U .rkrCD5 y16 mat16 ∧
    evalPanel2U .west2017  y16 mat16 < evalPanel2U .rkrCD5 y16 mat16 ∧
    evalPanel2U .gaujoux19 y16 mat16 < evalPanel2U .rkrCD5 y16 mat16 := by
  decide

-- 6. BLIND external ACT1 clinical trial (GSE12251, n = 23): RKR-CD5 strictly beats Arijs 2009 & 2010
theorem blind_gse12251_beats_both_arijs :
    evalPanel2U .rkrCD5 y12 mat12 = 258 ∧
    evalPanel2U .arijs2009 y12 mat12 < evalPanel2U .rkrCD5 y12 mat12 ∧
    evalPanel2U .arijs2010 y12 mat12 < evalPanel2U .rkrCD5 y12 mat12 := by
  decide

-- 7. BLIND cross-platform clinical trial (GSE73661, GPL6244, n = 23): RKR-CD5 beats 3 of 4 published
theorem blind_gse73661_beats_3_of_4 :
    evalPanel2U .rkrCD5 y73 mat73 = 198 ∧
    evalPanel2U .arijs2010 y73 mat73 < evalPanel2U .rkrCD5 y73 mat73 ∧
    evalPanel2U .west2017  y73 mat73 < evalPanel2U .rkrCD5 y73 mat73 ∧
    evalPanel2U .gaujoux19 y73 mat73 < evalPanel2U .rkrCD5 y73 mat73 := by
  decide

-- 8. BLIND Phase 3 PURSUIT Golimumab trial (GSE92415, GPL13158, n = 59): RKR-CD5 strictly beats ALL 4 published!
theorem blind_gse92415_pursuit_beats_all_4_published :
    evalPanel2U .rkrCD5 y92 mat92 = 1173 ∧
    evalPanel2U .arijs2009 y92 mat92 < evalPanel2U .rkrCD5 y92 mat92 ∧
    evalPanel2U .arijs2010 y92 mat92 < evalPanel2U .rkrCD5 y92 mat92 ∧
    evalPanel2U .west2017  y92 mat92 < evalPanel2U .rkrCD5 y92 mat92 ∧
    evalPanel2U .gaujoux19 y92 mat92 < evalPanel2U .rkrCD5 y92 mat92 := by
  decide

-- 9. Master Zero-Axiom Theorem: 4-Trial Mean ROC-AUC across all 166 patients (3 platforms, 2 drugs) beats ALL 4 published
theorem four_trial_mean_auc_beats_all_4_published :
    let mRKR := mean4Scaled (evalPanel2U .rkrCD5 y16 mat16) (evalPanel2U .rkrCD5 y12 mat12) (evalPanel2U .rkrCD5 y73 mat73) (evalPanel2U .rkrCD5 y92 mat92)
    let mA09 := mean4Scaled (evalPanel2U .arijs2009 y16 mat16) (evalPanel2U .arijs2009 y12 mat12) (evalPanel2U .arijs2009 y73 mat73) (evalPanel2U .arijs2009 y92 mat92)
    let mA10 := mean4Scaled (evalPanel2U .arijs2010 y16 mat16) (evalPanel2U .arijs2010 y12 mat12) (evalPanel2U .arijs2010 y73 mat73) (evalPanel2U .arijs2010 y92 mat92)
    let mW17 := mean4Scaled (evalPanel2U .west2017 y16 mat16) (evalPanel2U .west2017 y12 mat12) (evalPanel2U .west2017 y73 mat73) (evalPanel2U .west2017 y92 mat92)
    let mG19 := mean4Scaled (evalPanel2U .gaujoux19 y16 mat16) (evalPanel2U .gaujoux19 y12 mat12) (evalPanel2U .gaujoux19 y73 mat73) (evalPanel2U .gaujoux19 y92 mat92)
    mA09 < mRKR ∧ mA10 < mRKR ∧ mW17 < mRKR ∧ mG19 < mRKR := by
  decide

end RKRCrohnsAntiTNF

-- ============================================================================
-- MODULE 03_Gut_Microbiome_DNA
-- ============================================================================

/-
  RKR Medical — Self-Certifying Zero-Axiom Lean 4 Proof for Crohn's / IBD Microbiome Dysbiosis
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019, ibdmdb.org)
  Cohort: 130 unique human subjects across 5 US hospitals (MGH, Cedars-Sinai, Cincinnati, MGH Pediatrics, Emory)
          - Crohn's Disease (CD): 65 subjects
          - Ulcerative Colitis (UC): 38 subjects
          - Healthy Controls (nonIBD): 27 subjects

  100% Self-Certifying: Lean 4 executes all 5 equal-weight microbial indices (0 fitted weights)
  directly on the embedded raw MetaPhlAn2 species vectors (10^-3 log2(abundance + 0.01) units)
  for both single-stool baseline and subject-mean longitudinal profiles, proving exact integer
  Mann-Whitney U (2 * U) ROC-AUC superiority by pure kernel reduction with zero axioms.

  Bare Lean 4 v4.33.1: no Mathlib, no sorry, no native_decide, zero warnings.
  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks LLP. MIT License.
-/


namespace RKRCrohnsIBDMDB

/-- 12-feature MetaPhlAn2 vector per subject (10^-3 log2(abundance + 0.01) units):
    f0:Gevers_num, f1:Gevers_den, f2:F.prausnitzii, f3:R.hominis, f4:E.coli,
    f5:Enterobacteriaceae, f6:C.bolteae, f7:C.symbiosum,
    f8:E.rectale, f9:A.shahii, f10:A.putredinis, f11:Subdoligranulum -/
structure SubjectRow where
  f0  : Int
  f1  : Int
  f2  : Int
  f3  : Int
  f4  : Int
  f5  : Int
  f6  : Int
  f7  : Int
  f8  : Int
  f9  : Int
  f10 : Int
  f11 : Int

inductive Model
  | rkrMB8b
  | geversMD
  | fpDepl
  | rhDepl
  | ecFpRatio

def scoreSubject (m : Model) (r : SubjectRow) : Int :=
  match m with
  | .rkrMB8b   => (r.f5 + r.f6 + r.f7 + r.f4) - (r.f8 + r.f9 + r.f10 + r.f11)
  | .geversMD  => r.f0 - r.f1
  | .fpDepl    => -r.f2
  | .rhDepl    => -r.f3
  | .ecFpRatio => r.f4 - r.f2

def pairPts (p n : Int) : Nat :=
  if p > n then 2 else if p == n then 1 else 0

def countVsNegs (p : Int) : List Int -> Nat
  | [] => 0
  | n :: ns => pairPts p n + countVsNegs p ns

def sumPosVsNegs : List Int -> List Int -> Nat
  | [], _ => 0
  | p :: ps, negs => countVsNegs p negs + sumPosVsNegs ps negs

def evalModel2U (m : Model) (posMat negMat : List SubjectRow) : Nat :=
  sumPosVsNegs (posMat.map (scoreSubject m)) (negMat.map (scoreSubject m))

-- Baseline (first stool visit) MetaPhlAn2 matrices (10^-3 log2(x + 0.01) units)
def baseCD : List SubjectRow :=
  [
    ⟨-4875, -26, -3507, -6644, -6611, -6575, -6297, -6586, -6644, -6644, -6644, -6130⟩,
    ⟨-4091, -128, -6644, -6630, -6644, -6644, -4797, -6644, -6378, -6644, -6644, -6578⟩,
    ⟨-2363, -307, -6340, -6644, -2900, -2773, -6644, -6639, -6595, -6644, -6244, -6644⟩,
    ⟨-6640, 1, -6627, -5289, -6644, -6644, -4960, -5821, -6644, -6644, -6644, -5494⟩,
    ⟨-982, -1011, -6043, -6630, -2571, -2497, -6643, -6644, -6159, -6615, -6308, -4853⟩,
    ⟨-5964, -8, -3632, -6522, -6628, -6189, -6613, -6644, -5755, -6644, -2993, -3993⟩,
    ⟨-5540, -25, -3119, -6644, -5766, -5670, -6644, -6644, -2231, -6644, -4259, -4232⟩,
    ⟨-5775, -1, -4184, -6187, -6199, -5988, -6644, -6644, -6301, -6644, -3421, -4205⟩,
    ⟨-5295, -74, -4460, -6568, -6494, -6355, -6614, -6644, -3345, -5854, -4395, -5389⟩,
    ⟨-6133, 4, -4147, -6644, -6241, -6133, -6644, -6644, -5173, -4852, -2007, -5314⟩,
    ⟨-1200, -790, -6644, -6644, -1420, -1347, -1573, -6162, -4940, -6644, -6644, -6536⟩,
    ⟨-6504, -18, -3859, -6406, -6644, -6620, -6644, -6644, -6382, -4531, -3660, -3604⟩,
    ⟨-4648, -546, -5456, -6326, -5402, -5391, -6388, -6629, -5731, -5450, -5713, -3583⟩,
    ⟨-6644, -15, -3551, -6445, -6644, -6644, -6644, -6547, -6271, -3852, -2263, -3008⟩,
    ⟨-6271, -31, -5845, -6644, -6529, -6476, -4909, -6637, -4674, -6644, -3756, -4077⟩,
    ⟨-3316, -128, -3008, -6294, -3329, -3329, -6640, -6644, -5748, -6644, -6644, -6528⟩,
    ⟨-1870, -445, -4412, -6510, -2180, -2140, -4410, -6635, -6473, -6534, -4665, -5838⟩,
    ⟨-6594, -79, -4248, -6481, -6644, -6644, -4277, -6644, -3493, -6644, -6644, -5844⟩,
    ⟨-126, -3395, -6644, -6644, -688, -681, -6644, -6644, -6644, -6644, -6644, -6644⟩,
    ⟨-5827, -68, -3691, -6354, -6644, -6620, -6607, -6644, -3156, -6644, -6644, -6404⟩,
    ⟨-5235, -24, -2403, -6644, -6644, -6644, -6552, -6461, -4126, -6644, -6644, -6581⟩,
    ⟨-3760, -112, -2366, -6592, -6644, -5693, -6644, -6644, -4835, -6278, -3396, -2902⟩,
    ⟨-2979, -194, -3138, -6644, -6104, -3670, -6220, -6396, -6611, -6644, -6013, -5179⟩,
    ⟨-5965, -65, -3311, -6644, -6527, -6045, -6516, -6644, -5005, -4923, -3885, -4537⟩,
    ⟨-3895, -136, -3147, -6644, -5296, -5133, -6473, -6556, -5589, -6644, -6644, -5279⟩,
    ⟨-5256, -72, -4288, -6632, -6604, -6568, -6549, -6626, -5439, -5998, -4631, -4384⟩,
    ⟨-2939, -923, -4602, -6644, -2997, -2997, -6644, -6457, -6644, -6644, -6644, -6370⟩,
    ⟨-3607, -102, -5384, -6644, -5671, -4987, -5539, -6597, -6312, -6644, -4236, -6295⟩,
    ⟨-3849, -79, -6635, -6644, -5283, -5201, -6577, -5109, -6644, -6644, -6644, -5259⟩,
    ⟨-2602, -352, -1929, -6484, -6590, -6513, -6588, -6636, -5506, -6644, -6644, -6140⟩,
    ⟨-5442, -14, -3219, -5733, -6356, -6297, -6604, -6578, -6333, -5312, -3283, -5296⟩,
    ⟨-6584, -115, -5140, -4437, -6630, -6584, -5060, -6227, -6644, -6194, -5246, -5202⟩,
    ⟨-4898, -102, -2713, -5905, -4947, -4947, -6428, -6526, -5938, -6644, -6644, -4755⟩,
    ⟨-3907, -237, -2398, -6295, -6188, -6188, -5329, -6577, -3539, -6644, -3889, -4577⟩,
    ⟨-3605, -220, -1752, -6569, -6055, -6011, -6586, -6466, -6387, -6395, -6644, -5403⟩,
    ⟨-6582, 10, -6532, -6141, -6644, -6583, -4653, -4439, -6377, -6644, -6644, -3076⟩,
    ⟨-5880, -31, -4556, -6380, -6562, -6562, -5307, -6337, -6098, -6644, -6627, -4626⟩,
    ⟨-5533, -8, -3792, -6372, -5877, -5721, -6644, -6644, -6631, -6454, -4775, -4625⟩,
    ⟨-5688, -32, -2431, -6427, -6442, -6435, -6642, -6644, -4477, -6528, -4524, -5687⟩,
    ⟨-5718, -15, -4530, -6099, -5782, -5733, -6624, -6618, -6178, -6171, -4949, -4966⟩,
    ⟨-5228, -21, -2432, -6593, -6644, -6644, -6641, -6644, -4258, -6644, -6644, -5392⟩,
    ⟨-4908, -28, -4693, -6637, -5040, -4938, -6004, -6644, -5470, -6383, -6644, -5490⟩,
    ⟨-139, -6144, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644⟩,
    ⟨-6456, -15, -6555, -6440, -6477, -6477, -5825, -6615, -6380, -6644, -3264, -6387⟩,
    ⟨-5691, -20, -5440, -6644, -6304, -6251, -6619, -6577, -6008, -6644, -2810, -6246⟩,
    ⟨-733, -1338, -2317, -6644, -6614, -1701, -4466, -6644, -6644, -6644, -6371, -6334⟩,
    ⟨-3211, -378, -5521, -6643, -5996, -5910, -6115, -4286, -4918, -6644, -6644, -4244⟩,
    ⟨-5337, -130, -3741, -6564, -6518, -6518, -6375, -6644, -5274, -6269, -3536, -5643⟩,
    ⟨-3824, -142, -2630, -5837, -6595, -6473, -6556, -6604, -4121, -4859, -4614, -4232⟩,
    ⟨-6620, -35, -3529, -6623, -6644, -6644, -6644, -6644, -5779, -6380, -6632, -5970⟩,
    ⟨-6054, -42, -2657, -6447, -6075, -6075, -4972, -6630, -5025, -6644, -2794, -4275⟩,
    ⟨-701, -1543, -5184, -6644, -4008, -3962, -6634, -6619, -6577, -6644, -6644, -6228⟩,
    ⟨-4966, -18, -2220, -6496, -6639, -6522, -5253, -5173, -6644, -6644, -6644, -2190⟩,
    ⟨-6490, -185, -3733, -6626, -6644, -6519, -6644, -6644, -6644, -6491, -6372, -5930⟩,
    ⟨-6337, -26, -4042, -6604, -6628, -6601, -6624, -6644, -5852, -6579, -6644, -2957⟩,
    ⟨-5034, -20, -3856, -5231, -6644, -5034, -6644, -6644, -5885, -6644, -4323, -3959⟩,
    ⟨-2660, -220, -4430, -6543, -3680, -3674, -5500, -6573, -5826, -5221, -6644, -5634⟩,
    ⟨-3528, -167, -2083, -6644, -6644, -5982, -6644, -6644, -6072, -6265, -5764, -5335⟩,
    ⟨-6357, -95, -3829, -6393, -6644, -6629, -6634, -6644, -4738, -5824, -6593, -6211⟩,
    ⟨-4053, -96, -4919, -6644, -6546, -6546, -6644, -6644, -5397, -5847, -4048, -5879⟩,
    ⟨-4801, -138, -3196, -6644, -6627, -6614, -5375, -6600, -6644, -5681, -3040, -5527⟩,
    ⟨-144, -3446, -6644, -6644, -3059, -2479, -6644, -6644, -6644, -6644, -6644, -6644⟩,
    ⟨-1733, -1533, -5352, -6640, -2044, -1779, -6626, -6644, -6054, -6424, -5735, -5885⟩,
    ⟨-5372, -8, -4647, -6644, -6625, -6592, -5800, -6644, -6070, -5248, -4352, -4593⟩,
    ⟨-2607, -315, -3430, -6644, -4171, -4169, -6644, -6644, -3286, -6644, -5182, -3552⟩
  ]

def baseUC : List SubjectRow :=
  [
    ⟨-6644, -106, -4148, -6644, -6644, -6644, -6642, -6620, -6644, -6637, -3636, -4981⟩,
    ⟨-6598, -16, -5019, -6644, -6644, -6598, -6552, -6642, -6016, -6644, -6644, -5285⟩,
    ⟨-5353, -187, -3515, -6637, -5379, -5353, -6561, -6618, -6348, -6644, -4484, -2055⟩,
    ⟨-6438, -4, -3116, -6639, -6644, -6644, -6637, -6644, -5330, -6175, -4338, -4652⟩,
    ⟨-3653, -186, -3703, -6525, -5013, -4981, -6560, -6605, -5914, -4965, -6081, -5176⟩,
    ⟨-5531, -476, -3833, -6488, -6604, -6490, -6583, -6623, -2671, -6644, -6644, -5992⟩,
    ⟨-5291, -22, -6560, -6644, -6604, -6532, -6328, -6525, -6561, -6644, -6620, -5551⟩,
    ⟨-6447, 10, -3861, -6468, -6644, -6644, -6644, -6644, -4665, -6644, -3832, -5944⟩,
    ⟨-6083, 3, -4319, -6644, -6469, -6083, -6644, -6644, -6051, -5661, -3249, -5341⟩,
    ⟨-2210, -329, -1319, -5566, -5442, -4283, -6644, -6644, -4131, -6644, -6644, -6392⟩,
    ⟨-4378, -58, -1153, -4503, -6498, -5998, -6478, -6644, -2774, -6620, -5999, -6527⟩,
    ⟨-6445, 8, -4515, -6157, -6644, -6644, -6644, -6644, -6496, -6644, -6602, -5918⟩,
    ⟨-4783, -60, -1636, -6559, -6644, -6644, -6608, -6484, -6644, -6644, -6644, -6422⟩,
    ⟨-4420, -209, -2830, -6036, -5899, -5810, -5946, -6644, -6644, -6633, -6579, -4750⟩,
    ⟨-4520, -49, -4057, -6415, -5369, -5020, -6586, -6615, -6180, -6103, -5261, -5791⟩,
    ⟨-4571, -80, -1780, -6533, -5351, -5351, -6593, -6641, -4441, -6039, -6644, -4925⟩,
    ⟨-3651, -148, -3449, -6644, -4189, -3651, -6644, -6644, -3933, -6644, -6644, -5432⟩,
    ⟨-6027, -12, -3776, -6626, -6270, -6101, -6592, -6427, -6644, -5110, -6644, -5791⟩,
    ⟨-3417, -205, -4493, -6503, -3737, -3691, -5027, -6644, -1604, -6644, -6644, -6462⟩,
    ⟨-5754, -14, -2444, -6618, -6312, -6021, -6642, -6576, -6423, -6644, -6644, -4494⟩,
    ⟨-5800, -25, -3736, -6631, -6644, -6644, -6644, -6644, -4433, -5761, -4313, -6391⟩,
    ⟨-3545, -178, -4587, -6644, -4369, -4369, -5516, -6644, -5313, -5908, -3324, -5248⟩,
    ⟨-4592, -288, -4381, -6636, -5721, -5607, -6551, -6632, -5736, -6644, -6644, -3889⟩,
    ⟨-6644, 14, -4639, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -5253⟩,
    ⟨-5547, -215, -4839, -6644, -6644, -6644, -6644, -6644, -5796, -6644, -5306, -6080⟩,
    ⟨-3961, -292, -3039, -4998, -5318, -5081, -6644, -6644, -2401, -6386, -6644, -4536⟩,
    ⟨-4908, -37, -4193, -6355, -6143, -4913, -6644, -6644, -4919, -6284, -5783, -5224⟩,
    ⟨-1074, -907, -2538, -6644, -2520, -2065, -6644, -6644, -6644, -6644, -6644, -6511⟩,
    ⟨-5853, -1, -3114, -5816, -6644, -6617, -6609, -6641, -6117, -6644, -3015, -6484⟩,
    ⟨-5663, -50, -4000, -4799, -6644, -6616, -6644, -6644, -5738, -5127, -6575, -3790⟩,
    ⟨-169, -5267, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644, -6644⟩,
    ⟨-4385, -226, -2131, -3736, -5341, -5192, -6621, -6644, -4719, -6566, -6566, -4256⟩,
    ⟨-6591, -17, -2512, -6372, -6644, -6644, -6644, -6644, -5909, -5387, -4778, -3838⟩,
    ⟨-5146, -46, -2532, -6112, -6644, -6644, -6605, -6546, -3274, -6291, -6644, -4342⟩,
    ⟨-4605, -38, -2869, -5731, -6516, -6504, -6558, -6644, -4724, -6644, -6225, -5852⟩,
    ⟨-6614, -86, -5002, -6615, -6644, -6644, -6644, -6644, -6403, -5413, -4490, -6039⟩,
    ⟨-3416, -124, -2525, -5132, -6644, -6644, -6542, -6478, -6241, -6644, -6644, -6627⟩,
    ⟨-6409, -20, -3011, -6643, -6551, -6551, -6620, -6557, -2909, -6644, -6644, -4440⟩
  ]

def baseCtrl : List SubjectRow :=
  [
    ⟨-6281, -1354, -5146, -6606, -6616, -6540, -5609, -6644, -5643, -6644, -6429, -3145⟩,
    ⟨-2333, -317, -2703, -6433, -4084, -3997, -5316, -5155, -3215, -6644, -6644, -6414⟩,
    ⟨-4444, -162, -6421, -3526, -5443, -5443, -6580, -6644, -4045, -6644, -6469, -4382⟩,
    ⟨-3021, -234, -1853, -6626, -5998, -5864, -6218, -6570, -6644, -6644, -3496, -5579⟩,
    ⟨-6049, 1, -2675, -6319, -6632, -6632, -6644, -6644, -2133, -5831, -6644, -5184⟩,
    ⟨-5832, 4, -5040, -6644, -6644, -6429, -6644, -6644, -6616, -6644, -4008, -6644⟩,
    ⟨-3337, -454, -6644, -6644, -5815, -5036, -6644, -6632, -4882, -6644, -6644, -6564⟩,
    ⟨-5906, -180, -5687, -6057, -6022, -5988, -6073, -6643, -3725, -6102, -3773, -5011⟩,
    ⟨-5273, -57, -4447, -6593, -6612, -6598, -6644, -6644, -5575, -6427, -5198, -5468⟩,
    ⟨-5732, -53, -5175, -6560, -6555, -6555, -6636, -6644, -5357, -6035, -3240, -5070⟩,
    ⟨-3930, -303, -2455, -6643, -3930, -3930, -6622, -6644, -4212, -6117, -4054, -5136⟩,
    ⟨-6614, 3, -2174, -5563, -6632, -6632, -6632, -6644, -5126, -6462, -3766, -3057⟩,
    ⟨-4733, -653, -4943, -6564, -5527, -5485, -6457, -6590, -4911, -6641, -6499, -3924⟩,
    ⟨-5493, -24, -3440, -6330, -6644, -6644, -6644, -6644, -5056, -5841, -5616, -3637⟩,
    ⟨-4061, -131, -2307, -6393, -6644, -6644, -6644, -6644, -5496, -6606, -5795, -2315⟩,
    ⟨-5683, -18, -2918, -5456, -6644, -6634, -6644, -6644, -5504, -5335, -4268, -4378⟩,
    ⟨-6608, -26, -6278, -6472, -6608, -6608, -6644, -6644, -5332, -5025, -3707, -3413⟩,
    ⟨-6552, -58, -3867, -5890, -6552, -6552, -6628, -6644, -5898, -5352, -3770, -3784⟩,
    ⟨-4476, -46, -2455, -6630, -6644, -6644, -6644, -6644, -4608, -5157, -2702, -6408⟩,
    ⟨-6491, -26, -4246, -6617, -6644, -6601, -6526, -6639, -4270, -5668, -3403, -3718⟩,
    ⟨-5275, -14, -5726, -6644, -6194, -6110, -6617, -6644, -6639, -5232, -3894, -5979⟩,
    ⟨-6390, -20, -4055, -6599, -6482, -6396, -6642, -6644, -4998, -5869, -3341, -5259⟩,
    ⟨-6267, -11, -3410, -6501, -6634, -6634, -6644, -6644, -6464, -5544, -4434, -5434⟩,
    ⟨-6210, -5, -2897, -6567, -6644, -6644, -6644, -6644, -3685, -6469, -4390, -5780⟩,
    ⟨-5976, -85, -4668, -6298, -6644, -6636, -6644, -6644, -4952, -5845, -5219, -5464⟩,
    ⟨-6353, -44, -3746, -6614, -6644, -6644, -6616, -6617, -5666, -5369, -3652, -3436⟩,
    ⟨-1466, -725, -6644, -6644, -2123, -2096, -4995, -5333, -6644, -6644, -6644, -2021⟩
  ]

-- Subject-mean longitudinal MetaPhlAn2 matrices across all 1,638 HMP2 stool samples
def meanCD : List SubjectRow :=
  [
    ⟨-4821, -85, -5322, -6529, -6168, -6113, -6154, -6621, -6614, -6639, -6601, -5815⟩,
    ⟨-4550, -284, -6496, -6416, -6026, -5942, -6076, -6642, -5348, -6644, -6638, -6585⟩,
    ⟨-3327, -251, -5402, -6624, -3947, -3892, -6610, -6465, -5725, -6644, -5272, -6400⟩,
    ⟨-6518, -19, -6515, -5203, -6617, -6534, -5664, -5914, -6304, -6567, -6452, -5498⟩,
    ⟨-793, -1896, -6522, -6642, -2784, -1969, -5591, -6643, -6579, -6641, -6553, -6073⟩,
    ⟨-6156, -2, -3479, -6499, -6547, -6495, -6525, -6644, -5747, -6064, -3370, -3889⟩,
    ⟨-6462, -7, -2896, -6547, -6581, -6564, -6595, -6643, -3367, -6644, -4177, -3450⟩,
    ⟨-5194, -43, -3144, -6470, -6337, -6296, -6537, -6446, -6071, -6641, -4091, -4674⟩,
    ⟨-6161, -67, -4121, -6625, -6635, -6626, -6504, -6617, -4836, -6163, -4636, -5682⟩,
    ⟨-6133, 4, -4147, -6644, -6241, -6133, -6644, -6644, -5173, -4852, -2007, -5314⟩,
    ⟨-1200, -790, -6644, -6644, -1420, -1347, -1573, -6162, -4940, -6644, -6644, -6536⟩,
    ⟨-6551, -38, -4584, -6192, -6581, -6568, -6644, -6644, -6437, -4817, -3922, -4513⟩,
    ⟨-3981, -665, -6333, -6360, -5289, -5145, -6113, -6639, -5461, -5842, -6274, -3927⟩,
    ⟨-6644, -15, -3551, -6445, -6644, -6644, -6644, -6547, -6271, -3852, -2263, -3008⟩,
    ⟨-5092, -128, -4882, -6439, -6390, -6341, -5733, -6394, -5516, -6644, -5976, -4574⟩,
    ⟨-3721, -151, -3671, -6247, -4838, -3859, -6627, -6644, -5039, -6642, -6641, -6237⟩,
    ⟨-2635, -279, -6143, -6631, -3688, -3656, -5341, -6634, -5830, -6633, -6399, -6183⟩,
    ⟨-6240, -94, -2871, -6224, -6644, -6486, -6385, -6636, -3980, -6644, -6644, -5598⟩,
    ⟨-126, -3395, -6644, -6644, -688, -681, -6644, -6644, -6644, -6644, -6644, -6644⟩,
    ⟨-4779, -230, -2297, -6131, -6556, -6521, -6515, -6644, -3894, -6644, -6644, -6095⟩,
    ⟨-4615, -62, -2303, -6266, -6434, -6358, -6593, -6551, -3824, -6644, -6641, -6517⟩,
    ⟨-3760, -112, -2366, -6592, -6644, -5693, -6644, -6644, -4835, -6278, -3396, -2902⟩,
    ⟨-3750, -138, -2113, -6225, -6374, -5033, -6111, -6475, -6395, -6644, -5009, -4707⟩,
    ⟨-6066, -46, -3511, -6467, -6527, -6471, -6449, -6630, -4897, -5613, -4199, -4645⟩,
    ⟨-5492, -86, -3109, -6565, -6411, -6114, -6631, -6637, -5631, -6223, -5049, -5763⟩,
    ⟨-5256, -72, -4288, -6632, -6604, -6568, -6549, -6626, -5439, -5998, -4631, -4384⟩,
    ⟨-2939, -923, -4602, -6644, -2997, -2997, -6644, -6457, -6644, -6644, -6644, -6370⟩,
    ⟨-4618, -50, -5370, -6644, -5970, -5783, -6163, -6546, -5675, -6644, -4406, -6446⟩,
    ⟨-2514, -614, -6345, -6535, -3766, -3276, -6502, -6224, -6644, -6644, -6644, -5977⟩,
    ⟨-4169, -826, -2113, -6466, -6079, -5941, -6397, -6579, -4312, -6643, -6644, -5885⟩,
    ⟨-5085, -39, -3144, -6220, -6570, -6537, -6573, -6633, -4964, -5667, -3936, -6108⟩,
    ⟨-6584, -115, -5140, -4437, -6630, -6584, -5060, -6227, -6644, -6194, -5246, -5202⟩,
    ⟨-4898, -102, -2713, -5905, -4947, -4947, -6428, -6526, -5938, -6644, -6644, -4755⟩,
    ⟨-2516, -438, -3319, -6614, -5221, -4927, -5525, -6599, -3752, -6643, -4468, -4852⟩,
    ⟨-3658, -920, -3535, -6592, -5596, -5347, -6604, -6485, -4295, -6368, -6597, -5940⟩,
    ⟨-4492, -660, -6396, -6484, -5244, -4741, -5944, -5951, -6362, -6626, -6021, -5495⟩,
    ⟨-5561, -115, -4772, -6525, -6623, -6613, -5264, -6451, -4372, -6638, -6621, -4636⟩,
    ⟨-5503, -17, -3399, -6247, -5628, -5588, -6605, -6644, -6518, -6277, -4720, -4129⟩,
    ⟨-3851, -525, -5437, -6606, -5963, -5716, -6494, -6062, -6264, -6634, -6460, -6338⟩,
    ⟨-6544, -11, -4270, -6474, -6566, -6556, -6636, -6640, -4122, -5865, -4248, -5454⟩,
    ⟨-5795, -17, -3664, -6510, -6643, -6638, -6366, -6563, -4642, -6642, -6643, -5912⟩,
    ⟨-6402, -3, -4555, -6610, -6465, -6449, -6321, -6523, -5189, -5037, -6630, -5349⟩,
    ⟨-3771, -1154, -2959, -5991, -5192, -5080, -5527, -5425, -4398, -6644, -6644, -5219⟩,
    ⟨-6031, -32, -4489, -6499, -6451, -6415, -6560, -6640, -5148, -6644, -3465, -5433⟩,
    ⟨-5707, -40, -3107, -6644, -6374, -6348, -6630, -6564, -5921, -6644, -3726, -6316⟩,
    ⟨-3127, -492, -5091, -5502, -6031, -4280, -5799, -5135, -6567, -6644, -6490, -6388⟩,
    ⟨-4907, -92, -3072, -6644, -6368, -6117, -6534, -5970, -3949, -6460, -6637, -5244⟩,
    ⟨-5969, -64, -3090, -6633, -6620, -6612, -6426, -6643, -5396, -6459, -3587, -5662⟩,
    ⟨-4706, -91, -3490, -6321, -6639, -6625, -6628, -6630, -5719, -4620, -4183, -4782⟩,
    ⟨-5998, -64, -3232, -6524, -6338, -6139, -6642, -6624, -6300, -6204, -6599, -4532⟩,
    ⟨-6084, -28, -4133, -6496, -6184, -6126, -4645, -6508, -4669, -6644, -3179, -4918⟩,
    ⟨-2022, -884, -4293, -6327, -3551, -3388, -5849, -6575, -4931, -6639, -6642, -6497⟩,
    ⟨-4966, -18, -2220, -6496, -6639, -6522, -5253, -5173, -6644, -6644, -6644, -2190⟩,
    ⟨-6351, -65, -4618, -6434, -6577, -6554, -6163, -6563, -6643, -6276, -5737, -5036⟩,
    ⟨-6337, -26, -4042, -6604, -6628, -6601, -6624, -6644, -5852, -6579, -6644, -2957⟩,
    ⟨-4730, -70, -2867, -6477, -6617, -6492, -6600, -6642, -4299, -6644, -3370, -3698⟩,
    ⟨-2660, -220, -4430, -6543, -3680, -3674, -5500, -6573, -5826, -5221, -6644, -5634⟩,
    ⟨-5749, -471, -3113, -6219, -6639, -6593, -6612, -6641, -5367, -6289, -4306, -4893⟩,
    ⟨-6413, -56, -2995, -6519, -6604, -6585, -6577, -6413, -4802, -6410, -6030, -6132⟩,
    ⟨-4966, -352, -2576, -6488, -6443, -6325, -6552, -6636, -3281, -6190, -5228, -6109⟩,
    ⟨-6043, -104, -3916, -6537, -6524, -6493, -5269, -6364, -5682, -5875, -4299, -4684⟩,
    ⟨-1866, -2030, -6641, -6644, -3308, -2874, -6287, -5805, -6644, -6644, -6644, -6634⟩,
    ⟨-3986, -4277, -5561, -6634, -4842, -4022, -6623, -6618, -6447, -6391, -6353, -5772⟩,
    ⟨-5564, -6, -4011, -6644, -6434, -6407, -5731, -6629, -5789, -5851, -4069, -4575⟩,
    ⟨-5740, -44, -3313, -6644, -5983, -5969, -6185, -6601, -5507, -6172, -3828, -3334⟩
  ]

def meanUC : List SubjectRow :=
  [
    ⟨-6605, -74, -3175, -6644, -6624, -6607, -6634, -6628, -6616, -6643, -3358, -4826⟩,
    ⟨-6483, -74, -4603, -6643, -6537, -6527, -5717, -6627, -3905, -6641, -6522, -4677⟩,
    ⟨-4692, -111, -4595, -6594, -4749, -4699, -6022, -6605, -5579, -6559, -4308, -3440⟩,
    ⟨-5956, -16, -2866, -6317, -6195, -6102, -6631, -6644, -4482, -6117, -3829, -4216⟩,
    ⟨-3960, -226, -2932, -6024, -5847, -5732, -6576, -6599, -5997, -5382, -6544, -5443⟩,
    ⟨-4912, -107, -4640, -6601, -6352, -6085, -6530, -6516, -3709, -6639, -6606, -5267⟩,
    ⟨-5205, -18, -6042, -6644, -6562, -6481, -6277, -6547, -6348, -6642, -6631, -5488⟩,
    ⟨-5609, -68, -3730, -5646, -6634, -6622, -6617, -6637, -3720, -6644, -2006, -5431⟩,
    ⟨-6427, -34, -4542, -6440, -6534, -6434, -6636, -6644, -5595, -5918, -3583, -5556⟩,
    ⟨-5441, -40, -2595, -6047, -6469, -6264, -6609, -6621, -5002, -6644, -6642, -5568⟩,
    ⟨-4378, -58, -1153, -4503, -6498, -5998, -6478, -6644, -2774, -6620, -5999, -6527⟩,
    ⟨-6299, 4, -3306, -6555, -6630, -6616, -6602, -6635, -5496, -6631, -6617, -5784⟩,
    ⟨-5002, -104, -3191, -6507, -6583, -6538, -6361, -6280, -4551, -6644, -3471, -5860⟩,
    ⟨-3354, -317, -3424, -6156, -4881, -4780, -6265, -6556, -6644, -6640, -6500, -4214⟩,
    ⟨-4520, -49, -4057, -6415, -5369, -5020, -6586, -6615, -6180, -6103, -5261, -5791⟩,
    ⟨-5081, -260, -2416, -6139, -6001, -5939, -6593, -6454, -4479, -6078, -6643, -5706⟩,
    ⟨-4837, -280, -2821, -6469, -6183, -6049, -6559, -6439, -3687, -6349, -5588, -4515⟩,
    ⟨-6102, -18, -3317, -6580, -6566, -6439, -6561, -6469, -6635, -5219, -6639, -5892⟩,
    ⟨-5025, -157, -3243, -6623, -6067, -5890, -6406, -6605, -3212, -6341, -5117, -4662⟩,
    ⟨-5169, -70, -3576, -6463, -6198, -6143, -6569, -6570, -5795, -6644, -6644, -5054⟩,
    ⟨-3933, -694, -4229, -6633, -5334, -4633, -6644, -6644, -4441, -6414, -5731, -5417⟩,
    ⟨-5347, -82, -2610, -6586, -6319, -6242, -6321, -6446, -5421, -6047, -5313, -5450⟩,
    ⟨-4592, -288, -4381, -6636, -5721, -5607, -6551, -6632, -5736, -6644, -6644, -3889⟩,
    ⟨-4823, -430, -3823, -6209, -6135, -6016, -6527, -6588, -6620, -6637, -6520, -6302⟩,
    ⟨-5547, -215, -4839, -6644, -6644, -6644, -6644, -6644, -5796, -6644, -5306, -6080⟩,
    ⟨-3211, -638, -4016, -6291, -3677, -3621, -6629, -6521, -4228, -5821, -6470, -4318⟩,
    ⟨-4908, -37, -4193, -6355, -6143, -4913, -6644, -6644, -4919, -6284, -5783, -5224⟩,
    ⟨-4215, -418, -2083, -6144, -5564, -5303, -6126, -6147, -5233, -6640, -6587, -5194⟩,
    ⟨-6374, -5, -2424, -6279, -6561, -6548, -6552, -6637, -5380, -6644, -3890, -6403⟩,
    ⟨-5663, -50, -4000, -4799, -6644, -6616, -6644, -6644, -5738, -5127, -6575, -3790⟩,
    ⟨-4143, -397, -3883, -6627, -6191, -6132, -6101, -5906, -6399, -6644, -6492, -6243⟩,
    ⟨-4385, -226, -2131, -3736, -5341, -5192, -6621, -6644, -4719, -6566, -6566, -4256⟩,
    ⟨-6250, -72, -3144, -6430, -6331, -6304, -6630, -6644, -6016, -5679, -5311, -3582⟩,
    ⟨-5293, -97, -3988, -6525, -6590, -6526, -6557, -6572, -4300, -6574, -6644, -5522⟩,
    ⟨-5354, -1321, -4617, -6163, -6135, -5533, -6544, -6610, -5662, -6644, -6620, -6250⟩,
    ⟨-6380, -76, -3461, -6606, -6541, -6441, -6632, -6620, -5077, -6167, -5336, -5499⟩,
    ⟨-3758, -127, -2645, -6007, -6643, -6640, -6555, -6525, -5306, -6644, -6644, -4231⟩,
    ⟨-5249, -44, -2336, -6528, -6542, -6503, -6583, -6515, -3061, -6644, -6643, -4286⟩
  ]

def meanCtrl : List SubjectRow :=
  [
    ⟨-6370, -415, -3663, -6419, -6639, -6609, -6541, -6644, -4930, -6551, -4166, -3770⟩,
    ⟨-3890, -186, -2079, -6403, -5599, -5526, -6020, -5886, -3248, -6644, -6644, -6547⟩,
    ⟨-3867, -255, -3495, -6314, -4847, -4792, -6513, -6532, -4837, -6644, -5847, -4145⟩,
    ⟨-3651, -254, -2982, -6210, -6535, -6491, -6539, -6607, -6619, -6643, -4010, -5611⟩,
    ⟨-6091, -20, -2230, -6416, -6636, -6630, -6208, -6641, -4102, -6055, -6643, -5730⟩,
    ⟨-5315, -18, -3731, -6529, -6456, -6409, -6603, -6589, -5795, -6644, -5604, -5715⟩,
    ⟨-4921, -102, -5866, -6644, -5591, -5397, -6380, -6519, -4620, -6644, -6644, -6577⟩,
    ⟨-5830, -52, -3530, -6401, -6469, -6447, -6596, -6630, -3022, -5333, -3722, -5330⟩,
    ⟨-5889, -88, -3534, -6574, -6467, -6434, -6383, -6639, -5029, -6348, -4740, -5320⟩,
    ⟨-5466, -50, -4871, -6461, -6603, -6584, -6592, -6643, -4782, -5357, -3135, -4857⟩,
    ⟨-5386, -253, -2495, -6570, -5435, -5419, -6580, -6642, -4493, -5750, -4022, -5140⟩,
    ⟨-6568, -22, -3375, -6261, -6628, -6620, -6604, -6643, -5618, -6440, -4013, -4830⟩,
    ⟨-5192, -451, -6000, -6511, -6062, -6039, -6349, -6530, -4935, -6644, -6633, -4394⟩,
    ⟨-5910, -26, -4126, -6502, -6613, -6599, -6641, -6641, -5082, -5335, -4944, -4106⟩,
    ⟨-5247, -146, -2074, -6305, -6563, -6543, -6638, -6644, -4968, -6332, -5621, -2449⟩,
    ⟨-6052, -19, -2716, -5217, -6546, -6538, -6644, -6644, -4643, -5783, -4089, -4226⟩,
    ⟨-6431, -67, -5871, -6454, -6493, -6431, -6637, -6643, -5317, -5221, -4091, -3131⟩,
    ⟨-5790, -140, -3415, -5827, -6055, -5815, -6378, -6644, -5046, -5985, -4822, -3246⟩,
    ⟨-4490, -169, -2875, -5550, -6600, -6482, -6639, -6644, -4517, -5228, -3218, -5573⟩,
    ⟨-5942, -50, -3495, -6548, -6614, -5992, -6247, -6631, -4250, -6126, -4432, -2818⟩,
    ⟨-3939, -159, -3941, -6635, -6409, -6351, -6429, -6631, -6618, -5793, -3979, -4613⟩,
    ⟨-6550, -50, -2800, -6606, -6590, -6565, -6642, -6640, -3509, -5430, -3355, -4193⟩,
    ⟨-6109, -45, -2387, -5498, -6624, -6605, -6644, -6644, -4626, -5887, -4222, -4865⟩,
    ⟨-5240, -44, -2594, -6355, -6612, -6601, -6627, -6635, -4306, -6362, -4827, -5649⟩,
    ⟨-5805, -72, -3569, -6233, -6371, -6344, -6643, -6644, -4192, -5951, -4322, -4770⟩,
    ⟨-6391, -80, -3979, -6376, -6644, -6644, -6620, -6632, -5143, -5884, -4459, -4537⟩,
    ⟨-3285, -368, -3236, -6251, -5127, -4689, -5823, -5346, -5325, -6644, -6643, -4887⟩
  ]

def baseIBD : List SubjectRow := baseCD ++ baseUC
def meanIBD : List SubjectRow := meanCD ++ meanUC

-- 1. Cohort cardinalities (130 unique human subjects: 65 CD, 38 UC, 27 nonIBD)
theorem cohort_sizes :
    baseCD.length = 65 ∧ baseUC.length = 38 ∧ baseCtrl.length = 27 ∧
    baseCD.length + baseUC.length + baseCtrl.length = 130 ∧
    meanCD.length = 65 ∧ meanUC.length = 38 ∧ meanCtrl.length = 27 := by
  decide

-- 2. Baseline single-stool Crohn's Disease vs nonIBD (n = 92): RKR-MB8b strictly beats all 4 published
theorem baseline_cd_beats_all_4_published :
    evalModel2U .rkrMB8b baseCD baseCtrl = 2482 ∧
    evalModel2U .geversMD  baseCD baseCtrl < evalModel2U .rkrMB8b baseCD baseCtrl ∧
    evalModel2U .fpDepl    baseCD baseCtrl < evalModel2U .rkrMB8b baseCD baseCtrl ∧
    evalModel2U .rhDepl    baseCD baseCtrl < evalModel2U .rkrMB8b baseCD baseCtrl ∧
    evalModel2U .ecFpRatio baseCD baseCtrl < evalModel2U .rkrMB8b baseCD baseCtrl := by
  decide

-- 3. Baseline single-stool All IBD vs nonIBD (n = 130): RKR-MB8b strictly beats all 4 published
theorem baseline_ibd_beats_all_4_published :
    evalModel2U .rkrMB8b baseIBD baseCtrl = 4016 ∧
    evalModel2U .geversMD  baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
    evalModel2U .fpDepl    baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
    evalModel2U .rhDepl    baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
    evalModel2U .ecFpRatio baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl := by
  decide

-- 4. Subject-mean longitudinal Crohn's Disease vs nonIBD (n = 92): RKR-MB8b strictly beats all 4 published
theorem longitudinal_cd_beats_all_4_published :
    evalModel2U .rkrMB8b meanCD meanCtrl = 2570 ∧
    evalModel2U .geversMD  meanCD meanCtrl < evalModel2U .rkrMB8b meanCD meanCtrl ∧
    evalModel2U .fpDepl    meanCD meanCtrl < evalModel2U .rkrMB8b meanCD meanCtrl ∧
    evalModel2U .rhDepl    meanCD meanCtrl < evalModel2U .rkrMB8b meanCD meanCtrl ∧
    evalModel2U .ecFpRatio meanCD meanCtrl < evalModel2U .rkrMB8b meanCD meanCtrl := by
  decide

-- 5. Subject-mean longitudinal All IBD vs nonIBD (n = 130): RKR-MB8b strictly beats all 4 published
theorem longitudinal_ibd_beats_all_4_published :
    evalModel2U .rkrMB8b meanIBD meanCtrl = 4108 ∧
    evalModel2U .geversMD  meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
    evalModel2U .fpDepl    meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
    evalModel2U .rhDepl    meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
    evalModel2U .ecFpRatio meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl := by
  decide

-- 6. Master Zero-Axiom Theorem: 16-of-16 strict ROC-AUC inequalities across all 4 cohorts vs all 4 published baselines
theorem universal_16of16_ibdmdb_knockout :
    (evalModel2U .geversMD  baseCD  baseCtrl < evalModel2U .rkrMB8b baseCD  baseCtrl ∧
     evalModel2U .fpDepl    baseCD  baseCtrl < evalModel2U .rkrMB8b baseCD  baseCtrl ∧
     evalModel2U .rhDepl    baseCD  baseCtrl < evalModel2U .rkrMB8b baseCD  baseCtrl ∧
     evalModel2U .ecFpRatio baseCD  baseCtrl < evalModel2U .rkrMB8b baseCD  baseCtrl) ∧
    (evalModel2U .geversMD  baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
     evalModel2U .fpDepl    baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
     evalModel2U .rhDepl    baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl ∧
     evalModel2U .ecFpRatio baseIBD baseCtrl < evalModel2U .rkrMB8b baseIBD baseCtrl) ∧
    (evalModel2U .geversMD  meanCD  meanCtrl < evalModel2U .rkrMB8b meanCD  meanCtrl ∧
     evalModel2U .fpDepl    meanCD  meanCtrl < evalModel2U .rkrMB8b meanCD  meanCtrl ∧
     evalModel2U .rhDepl    meanCD  meanCtrl < evalModel2U .rkrMB8b meanCD  meanCtrl ∧
     evalModel2U .ecFpRatio meanCD  meanCtrl < evalModel2U .rkrMB8b meanCD  meanCtrl) ∧
    (evalModel2U .geversMD  meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
     evalModel2U .fpDepl    meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
     evalModel2U .rhDepl    meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl ∧
     evalModel2U .ecFpRatio meanIBD meanCtrl < evalModel2U .rkrMB8b meanIBD meanCtrl) := by
  decide

end RKRCrohnsIBDMDB

-- ============================================================================
-- MODULE 04_Pediatric_RISK_Ileal
-- ============================================================================

/-
  RKR Medical — Self-Certifying Zero-Axiom Lean 4 Proof for Pediatric Crohn's Disease (RISK Cohort)
  Dataset: NCBI GEO GSE57945 (Haberman et al., JCI 2014; Kugathasan et al., The Lancet 2017)
  Cohort: 254 treatment-naive human children (ileal RNA-seq biopsies at diagnosis)
          - Crohn's Disease (CD): 174 children (143 Ileal CD [iCD], 31 Colonic CD [cCD])
            - Deep Ileal Ulceration: 63 Yes vs 111 No
          - Ulcerative Colitis (UC): 38 children
          - Healthy Controls (Not IBD): 42 children

  100% Self-Certifying: Lean 4 executes all 6 equal-weight RNA-seq models (0 fitted weights)
  directly on the embedded raw 254-child expression vectors (10^-3 log2(RPKM + 0.1) units)
  and proves all 20-of-20 strict ROC-AUC inequalities by kernel reduction with zero axioms.

  Bare Lean 4 v4.33.1: no Mathlib, no sorry, no native_decide, zero warnings.
  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks LLP. MIT License.
-/


namespace RKRCrohnsRISK

/-- 7-gene ileal RNA-seq vector per child (10^-3 log2(RPKM + 0.1) units):
    g0:DUOX2, g1:APOA1, g2:S100A8, g3:OSM, g4:CXCL9, g5:CUBN, g6:TMIGD1 -/
structure ChildRow where
  g0 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  g4 : Int
  g5 : Int
  g6 : Int

inductive Model
  | rkrRISK6c
  | habermanRat
  | habermanD2
  | habermanA1
  | s100a8
  | westOSM

def scoreChild (m : Model) (r : ChildRow) : Int :=
  match m with
  | .rkrRISK6c   => (r.g2 + r.g3 + r.g4) - (r.g1 + r.g5 + r.g6)
  | .habermanRat => r.g0 - r.g1
  | .habermanD2  => r.g0
  | .habermanA1  => -r.g1
  | .s100a8      => r.g2
  | .westOSM     => r.g3

def pairPts (p n : Int) : Nat :=
  if p > n then 2 else if p == n then 1 else 0

def countVsNegs (p : Int) : List Int -> Nat
  | [] => 0
  | n :: ns => pairPts p n + countVsNegs p ns

def sumPosVsNegs : List Int -> List Int -> Nat
  | [], _ => 0
  | p :: ps, negs => countVsNegs p negs + sumPosVsNegs ps negs

def evalModel2U (m : Model) (posMat negMat : List ChildRow) : Nat :=
  sumPosVsNegs (posMat.map (scoreChild m)) (negMat.map (scoreChild m))

def matICDu : List ChildRow :=
  [
    ⟨6947, 5137, 7112, 2882, 6584, -1768, 4216⟩,
    ⟨5342, 5263, 7295, 1281, 8349, -457, 4103⟩,
    ⟨-571, 4596, 10776, 4580, 7780, -2329, -1311⟩,
    ⟨2041, 10650, 2003, -1485, 6884, 5187, 6977⟩,
    ⟨5978, 5593, 5515, 1124, 7067, 261, 5340⟩,
    ⟨6274, 7693, 11550, 7154, 5860, -552, 3511⟩,
    ⟨15, 10546, 6022, 2668, 5047, 4179, 6634⟩,
    ⟨6497, 6527, 7281, 1543, 7515, -774, 2037⟩,
    ⟨4132, 11973, 9210, 5213, 5016, 3057, 7794⟩,
    ⟨4705, 5272, 2963, -812, 3886, -957, 5419⟩,
    ⟨7709, 10327, 4795, 982, 4746, 2204, 7054⟩,
    ⟨4695, 8762, 4251, 1032, 8075, 2243, 5943⟩,
    ⟨4768, 9737, 6761, 799, 7059, 4309, 7898⟩,
    ⟨1103, 5322, 12227, 7160, 7206, -231, 2035⟩,
    ⟨3929, 4878, 5109, 1690, 5906, -946, 6435⟩,
    ⟨5155, 5042, 8591, 5573, 6218, -165, 5204⟩,
    ⟨5135, 6846, 6236, 69, 6292, 123, 5357⟩,
    ⟨6112, 8489, 7177, 2748, 8505, 2834, 6371⟩,
    ⟨5575, 6810, 4930, 367, 6931, 943, 4998⟩,
    ⟨4817, 4393, 7322, 1489, 5209, -820, 3424⟩,
    ⟨4882, 11474, 7170, 2744, 7528, 4013, 8303⟩,
    ⟨4699, 3445, 12051, 9777, 9729, -1963, 781⟩,
    ⟨7260, 1959, 7579, 3750, 7463, -1436, 2259⟩,
    ⟨7583, 4562, 5210, 1925, 5155, -1045, 5001⟩,
    ⟨6242, 4372, 8888, 2473, 6900, -2155, 3107⟩,
    ⟨3769, 9845, 5363, 853, 5457, 2715, 6097⟩,
    ⟨6843, 2480, 9891, 6296, 8963, -371, 1740⟩,
    ⟨6281, 8996, 6676, -66, 5662, 1721, 6170⟩,
    ⟨6254, 3472, 9916, 5202, 8080, -1243, 2228⟩,
    ⟨6959, 6346, 9716, 2635, 7711, -792, 4928⟩,
    ⟨6562, 4849, 7729, 2896, 6849, -596, 4224⟩,
    ⟨6029, 4244, 6175, 1879, 5702, -1622, 4479⟩,
    ⟨6044, 5237, 9710, 5834, 7712, -1013, 4553⟩,
    ⟨3504, 10535, 4808, 779, 5299, 3033, 6954⟩,
    ⟨1517, 12403, 5361, 464, 4566, 3291, 6466⟩,
    ⟨3788, 9497, 6224, 1005, 6490, 1883, 6569⟩,
    ⟨6383, 7603, 5408, 718, 7309, 2033, 5101⟩,
    ⟨5489, 8409, 6747, 2291, 8334, 2684, 5759⟩,
    ⟨7117, 4358, 6900, 2632, 6279, -1417, 4751⟩,
    ⟨2718, 10356, 3927, 1134, 3021, 4844, 6970⟩,
    ⟨6444, 2413, 6431, 1897, 7000, -964, 4185⟩,
    ⟨6539, 9065, 6393, 748, 6902, 1682, 6791⟩,
    ⟨6641, 5520, 6716, 2335, 5732, 33, 5963⟩,
    ⟨5338, 2569, 10023, 4890, 7503, -1132, 975⟩,
    ⟨6986, 3959, 7823, 5365, 4722, -1562, 5377⟩,
    ⟨6330, 6178, 5319, 700, 5876, 515, 5220⟩,
    ⟨7425, 4699, 8365, 5051, 5470, -897, 3608⟩,
    ⟨7204, 3172, 8627, 5306, 7427, -958, 1817⟩,
    ⟨6600, 8808, 6620, 2743, 7373, 1497, 5844⟩,
    ⟨4445, 9490, 5354, 2661, 4745, 4376, 6776⟩,
    ⟨911, 10786, 2102, -1570, 6021, 5593, 7649⟩,
    ⟨2667, 6266, 8434, 3434, 7195, 840, 5839⟩,
    ⟨6240, 4172, 9032, 4152, 8289, -512, 3387⟩,
    ⟨6746, 7633, 10135, 5715, 8712, 816, 4666⟩,
    ⟨3361, 6675, 6130, 1955, 7324, 1367, 5442⟩,
    ⟨1808, 10004, 3079, -309, 3865, 4695, 8087⟩,
    ⟨5431, 8720, 7132, 1651, 7461, 2087, 5443⟩,
    ⟨5612, 9529, 6770, 1426, 8553, 3728, 6438⟩,
    ⟨5809, 3065, 7384, 3119, 7416, -1139, 3593⟩,
    ⟨4606, 4999, 6117, 3859, 7463, 338, 3835⟩,
    ⟨5798, 5457, 6674, 3226, 8098, 26, 5167⟩,
    ⟨4445, 7663, 8318, 4367, 8166, 1338, 5988⟩,
    ⟨4727, 10771, 5975, 2136, 5648, 2065, 6106⟩
  ]

def matICDn : List ChildRow :=
  [
    ⟨7217, 7805, 4644, -2039, 5281, -369, 6159⟩,
    ⟨861, 1332, 9200, 5891, 7220, -1278, 794⟩,
    ⟨6925, 8131, 8253, 4858, 8287, 255, 5221⟩,
    ⟨-1811, 11821, 621, -2312, 2721, 6412, 7325⟩,
    ⟨4128, 4345, 8830, 4725, 8507, -1436, 446⟩,
    ⟨5235, 1834, 5045, 1376, 9236, -523, 3354⟩,
    ⟨5463, 6728, 7198, 2258, 7177, -953, 5026⟩,
    ⟨1460, 9676, 3279, -152, 3576, 5180, 7044⟩,
    ⟨3255, 5327, 2720, 275, 3379, -375, 4156⟩,
    ⟨5545, 7743, 5604, 1705, 4820, 1599, 6428⟩,
    ⟨3875, 11088, 3881, -2703, 4587, 4738, 7543⟩,
    ⟨15, 9342, 5619, 2475, 4468, 4067, 7050⟩,
    ⟨6099, -321, 2870, -1187, 4872, -2237, 6189⟩,
    ⟨6777, 6953, 5078, -160, 7991, -215, 6325⟩,
    ⟨3470, 11223, 6414, 1837, 3308, 1012, 5464⟩,
    ⟨5583, 9218, 9063, 2789, 5558, 1514, 4731⟩,
    ⟨1783, 11202, 4060, -3, 1886, 2687, 6106⟩,
    ⟨5039, 10744, 4545, 387, 7039, 3504, 6537⟩,
    ⟨1829, 12024, 3145, -1112, 5458, 5758, 7900⟩,
    ⟨-1400, 11084, 2740, -1338, 3965, 4544, 7125⟩,
    ⟨6706, 8507, 7171, 3212, 6841, 1391, 6872⟩,
    ⟨6404, 9461, 7806, 1571, 7642, 1615, 6348⟩,
    ⟨7653, 7344, 8114, 2144, 5799, -1057, 5018⟩,
    ⟨3374, 10557, 6780, 239, 4376, -12, 5494⟩,
    ⟨6354, 9545, 6656, 2295, 4237, 3963, 7372⟩,
    ⟨5390, 4904, 3214, -914, 4335, -890, 6473⟩,
    ⟨6051, 8941, 5852, 1727, 6729, 3072, 6782⟩,
    ⟨6660, 4366, 6343, 941, 5612, -612, 3490⟩,
    ⟨2539, 10504, 3679, -148, 6469, 4451, 6989⟩,
    ⟨7063, 6170, 7329, 1464, 6697, -690, 5033⟩,
    ⟨344, 13126, 3136, -931, 5545, 4090, 7558⟩,
    ⟨4881, 9148, 2531, -325, 5810, 1986, 4952⟩,
    ⟨1265, 11903, 3215, -1796, 6285, 3470, 7139⟩,
    ⟨4729, 4596, 6609, 2979, 8241, -934, 3667⟩,
    ⟨3179, 8980, 8363, 2740, 4356, -622, 3904⟩,
    ⟨5478, 11472, 6366, 735, 5150, 1173, 5565⟩,
    ⟨-130, 13482, 3838, -42, 1069, 2604, 6167⟩,
    ⟨3690, 9579, 3924, 199, 5184, 3015, 6472⟩,
    ⟨6148, 10396, 6090, 760, 7448, 2473, 6343⟩,
    ⟨4147, 9361, 6547, 3166, 6983, 3669, 7111⟩,
    ⟨5337, 5947, 8004, 1356, 5580, -954, 4384⟩,
    ⟨6477, 7234, 5749, 2977, 6456, 91, 5686⟩,
    ⟨7115, 6485, 7588, 2873, 7043, -1093, 5014⟩,
    ⟨4990, 11178, 6105, 1018, 5618, 4426, 7655⟩,
    ⟨5212, 10159, 9398, 3480, 6048, 1363, 5509⟩,
    ⟨5345, 10161, 5347, 1301, 6320, 3367, 6989⟩,
    ⟨4364, 8273, 6967, -63, 6863, 1208, 5847⟩,
    ⟨2567, 10356, 4311, 1761, 4342, 4731, 7792⟩,
    ⟨7184, 2143, 6496, 2523, 8208, -1588, 2411⟩,
    ⟨-166, 11300, 5345, 1381, 3564, 4404, 7560⟩,
    ⟨5204, 7203, 4210, 1107, 5814, 1117, 5173⟩,
    ⟨4758, 9706, 3521, -315, 6789, 3746, 7165⟩,
    ⟨5208, 10721, 641, -1290, 5157, 3456, 7229⟩,
    ⟨1325, 10498, 2233, -283, 7308, 4618, 6994⟩,
    ⟨6497, 8205, 7272, 2777, 6732, 873, 5866⟩,
    ⟨6102, 5614, 7520, 3606, 7089, 499, 4502⟩,
    ⟨4709, 7947, 5873, 258, 4964, 2528, 6093⟩,
    ⟨3619, 8288, 6488, 1398, 7133, 86, 3907⟩,
    ⟨4141, 9419, 4827, 351, 8070, 1031, 5614⟩,
    ⟨962, 12052, 2715, -1427, 1980, 5353, 7601⟩,
    ⟨6891, 8170, 5800, 840, 6989, 1129, 6409⟩,
    ⟨-727, 11378, 2343, -1735, 2227, 5592, 8070⟩,
    ⟨4815, 11047, 3201, 1042, 4601, 4082, 7397⟩,
    ⟨1298, 8684, 4307, 547, 5067, 2670, 4804⟩,
    ⟨210, 9481, 2430, -2692, 4134, 5167, 7299⟩,
    ⟨5022, 9798, 6440, 3636, 7313, 3129, 6500⟩,
    ⟨3533, 8843, 2428, 350, 7888, 4157, 7296⟩,
    ⟨-852, 11489, 3405, 1229, 4450, 5814, 8075⟩,
    ⟨5798, 6277, 5950, 2120, 7287, -343, 4946⟩,
    ⟨4161, 11075, 3543, -842, 5446, 4421, 7664⟩,
    ⟨6689, 4192, 7492, 3682, 6700, -373, 5690⟩,
    ⟨3432, 10950, 5098, 469, 4081, 5543, 8123⟩,
    ⟨-625, 10672, 5537, 1518, 3084, 5285, 8254⟩,
    ⟨4581, 9760, 5714, 2332, 6691, 2903, 6803⟩,
    ⟨5911, 7265, 6540, 3078, 6030, 2082, 5423⟩,
    ⟨4180, 8945, 3953, 500, 5790, 3810, 7153⟩,
    ⟨4762, 10234, 4886, -204, 5997, 3671, 7592⟩,
    ⟨5047, 6409, 6340, 2090, 5967, 69, 5940⟩,
    ⟨3702, 8679, 4160, 1037, 5906, 3145, 6135⟩,
    ⟨4172, 11469, 5433, 3257, 6269, 3993, 7392⟩
  ]

def matCCDu : List ChildRow :=
  [
    
  ]

def matCCDn : List ChildRow :=
  [
    ⟨9, 10371, 1944, -1993, 5961, 5087, 7881⟩,
    ⟨3019, 10214, 2147, -2438, 6434, 5345, 7623⟩,
    ⟨5820, 8410, 5136, 93, 6296, 3659, 6196⟩,
    ⟨3399, 11902, 4805, 875, 5388, 5216, 7119⟩,
    ⟨1436, 8895, 3573, -94, 6743, 4625, 7452⟩,
    ⟨-428, 10788, 3471, 1211, 3422, 5718, 7480⟩,
    ⟨-700, 9983, 3538, -310, 2878, 5457, 7821⟩,
    ⟨4154, 10907, 8319, 3962, 5678, 4968, 7589⟩,
    ⟨6469, 3923, 6485, 2059, 7075, -934, 4087⟩,
    ⟨7900, 7777, 8212, 1634, 7240, -427, 5947⟩,
    ⟨4323, 2044, 10335, 6278, 6599, -2900, 3685⟩,
    ⟨4631, 9491, 5581, 131, 7423, 2461, 6589⟩,
    ⟨6330, 2159, 8343, 3845, 9349, -970, 1304⟩,
    ⟨7023, 6417, 7781, 2859, 7728, -1291, 5059⟩,
    ⟨3135, 11834, 3529, -1305, 5391, 4438, 7801⟩,
    ⟨6342, 4939, 7915, 1642, 8538, -1022, 2789⟩,
    ⟨4642, 10887, 4489, 816, 5341, 4601, 7278⟩,
    ⟨4881, 9869, 3263, -1541, 7485, 4021, 7010⟩,
    ⟨3506, 10673, 6049, 2920, 3928, 4614, 6956⟩,
    ⟨4282, 7129, 5301, 1119, 8389, 1716, 4969⟩,
    ⟨3404, 10118, 3044, -1067, 6452, 5061, 7692⟩,
    ⟨2956, 8068, 1532, -389, 3087, 4320, 6838⟩,
    ⟨4659, 9318, 5136, 11, 7306, 2459, 6510⟩,
    ⟨7781, 1947, 7139, 3482, 4185, -1859, 4371⟩,
    ⟨5104, 5380, 8793, 4245, 7465, -1607, 3694⟩,
    ⟨1768, 11278, 3548, -487, 4781, 2872, 5993⟩,
    ⟨5049, 10211, 4297, 308, 3808, 4723, 7217⟩,
    ⟨6846, 8158, 5963, 1180, 8353, -109, 5927⟩,
    ⟨-1845, 11160, 1790, -1409, 3459, 6705, 8475⟩,
    ⟨3537, 8840, 2950, -1185, 4429, 4144, 7221⟩,
    ⟨-724, 11923, 3381, -605, 2056, 5790, 7855⟩
  ]

def matUC : List ChildRow :=
  [
    ⟨4566, 10776, 5032, 869, 3924, 3665, 7562⟩,
    ⟨2790, 12182, 8082, 1501, 3764, 3243, 6917⟩,
    ⟨1867, 11506, 1558, -1684, 3827, 5470, 7998⟩,
    ⟨1570, 9332, 2310, -237, 5730, 3638, 6224⟩,
    ⟨5425, 4649, 7517, 1456, 6503, -1042, 3290⟩,
    ⟨-268, 12638, 2664, -749, 4150, 3584, 7742⟩,
    ⟨4306, 10468, 6923, -227, 3128, 1539, 5241⟩,
    ⟨4599, 11100, 5646, 487, 1866, 1942, 5954⟩,
    ⟨4268, 9415, 3652, -619, 3975, 3358, 6990⟩,
    ⟨-14, 12427, 2949, -672, 1576, 4170, 7693⟩,
    ⟨3045, 12156, 3752, -2491, 3246, 4813, 7896⟩,
    ⟨1170, 11267, 3882, -781, 2565, 3826, 6428⟩,
    ⟨-1049, 11744, 4949, -3322, 798, 3219, 6706⟩,
    ⟨5972, 10562, 4236, 1193, 2763, 4119, 7177⟩,
    ⟨327, 14097, 5281, -609, 1153, 3003, 6734⟩,
    ⟨-786, 10066, 3866, 1303, 4239, 4478, 6875⟩,
    ⟨6594, 11651, 5253, 685, 3690, 4108, 7204⟩,
    ⟨-627, 9655, 1474, -1066, 4164, 4226, 6553⟩,
    ⟨3507, 11436, 4013, -1158, 6062, 4749, 7158⟩,
    ⟨1162, 10520, 3483, -1255, 4338, 5423, 7670⟩,
    ⟨5346, 9404, 5221, 2388, 3975, 2257, 5624⟩,
    ⟨4148, 10477, 2672, -662, 4444, 4549, 7427⟩,
    ⟨2357, 10098, 1864, 232, 4324, 3225, 6473⟩,
    ⟨429, 11190, 2862, -1896, 4162, 4919, 6938⟩,
    ⟨2273, 8938, 3915, -3322, 4178, 1499, 5328⟩,
    ⟨-744, 11651, 4790, 53, 3004, 6348, 8241⟩,
    ⟨2766, 10575, 3750, -1424, 5159, 3946, 6605⟩,
    ⟨-1235, 10497, 705, -2123, 687, 5246, 7194⟩,
    ⟨-679, 11281, 2982, 2801, 1361, 6572, 8015⟩,
    ⟨-530, 11641, 1405, -982, 2787, 5484, 7187⟩,
    ⟨214, 11389, 1236, -2730, 2547, 6081, 8061⟩,
    ⟨-1794, 11730, 894, -3322, 1085, 6433, 7892⟩,
    ⟨2820, 10359, 2534, -838, 4405, 3858, 6581⟩,
    ⟨214, 11586, 2253, -1628, 3412, 5364, 7833⟩,
    ⟨-1481, 11187, 1889, -1005, 1999, 5366, 7592⟩,
    ⟨1924, 13283, 5709, 1002, 3334, 3108, 5975⟩,
    ⟨-788, 10604, 3113, -2030, 2026, 5267, 8065⟩,
    ⟨1652, 10842, 1607, -2798, 4416, 5379, 7637⟩
  ]

def matCtrl : List ChildRow :=
  [
    ⟨-74, 12030, 1338, -3322, 2457, 5822, 7597⟩,
    ⟨-2163, 10842, 1163, -2179, 4912, 4896, 7095⟩,
    ⟨253, 10431, 1335, -1325, 4218, 4683, 6603⟩,
    ⟨1714, 10609, 1318, -1836, 5189, 3851, 6776⟩,
    ⟨-323, 12136, 1291, -3322, 1936, 5946, 7744⟩,
    ⟨1662, 12279, 1560, -2095, 2832, 4471, 7839⟩,
    ⟨-1272, 10811, 725, -790, 3316, 5269, 7260⟩,
    ⟨-366, 10113, 923, -1123, 5944, 4917, 6515⟩,
    ⟨-1704, 12397, 1283, -3322, 2540, 3891, 7390⟩,
    ⟨-615, 11122, 1605, -1967, 3608, 4619, 7280⟩,
    ⟨-1290, 12208, 4089, -2333, 1281, 3406, 7180⟩,
    ⟨2394, 9812, 1152, -1324, 4435, 5102, 7199⟩,
    ⟨4403, 9388, 1260, -1042, 5393, 3944, 6494⟩,
    ⟨135, 11912, 2354, -536, 2936, 3269, 6919⟩,
    ⟨2812, 9941, 1787, -804, 6817, 3789, 7005⟩,
    ⟨344, 13831, 3519, -2736, 2253, 4748, 7604⟩,
    ⟨1718, 12186, 2629, -1173, 4047, 2707, 6466⟩,
    ⟨2127, 11298, 3759, -1218, 3667, 2983, 5932⟩,
    ⟨-355, 12159, 3339, -757, 2586, 5225, 8016⟩,
    ⟨1937, 11779, 3495, -1371, 3469, 5641, 7870⟩,
    ⟨434, 12069, 5054, -30, 2169, 5794, 8275⟩,
    ⟨-674, 10363, 4821, -2431, 1148, 3806, 6611⟩,
    ⟨-440, 10037, 2597, -1047, 5020, 1486, 7470⟩,
    ⟨1129, 12997, 3132, -590, 2880, 2370, 4470⟩,
    ⟨-599, 14467, 3743, -1844, 2332, 5259, 7915⟩,
    ⟨-1039, 11869, 711, -2032, 2558, 5647, 8418⟩,
    ⟨-569, 9722, 2212, -1061, 4885, 4660, 6732⟩,
    ⟨2043, 9938, 1846, -1919, 4694, 4752, 7415⟩,
    ⟨3011, 11483, 1780, -3322, 2735, 5752, 8513⟩,
    ⟨311, 11268, 1658, -2218, 3695, 5472, 7634⟩,
    ⟨-18, 11544, 1009, -1660, 2604, 5430, 7776⟩,
    ⟨1312, 12091, 1413, -3322, 2803, 5971, 7955⟩,
    ⟨-712, 9819, -132, -2220, 3081, 5606, 7386⟩,
    ⟨-224, 10877, 1579, -2208, 3892, 5756, 7770⟩,
    ⟨4726, 10622, 4116, -989, 7267, 4191, 7468⟩,
    ⟨-1825, 11845, 1608, -2448, 1701, 5904, 8234⟩,
    ⟨2378, 11308, 2584, -619, 3834, 5359, 7770⟩,
    ⟨2279, 10930, 998, -1443, 2790, 6014, 7832⟩,
    ⟨-2800, 12061, 11, -2775, 1610, 6287, 8065⟩,
    ⟨-1394, 10338, 1306, -1268, 4948, 4182, 5989⟩,
    ⟨4921, 9950, 4737, 597, 5195, 4468, 7361⟩,
    ⟨2797, 10193, 2280, -242, 6553, 4801, 7574⟩
  ]

def matICD  : List ChildRow := matICDu ++ matICDn
def matCD   : List ChildRow := matICD ++ matCCDu ++ matCCDn
def matUlcY : List ChildRow := matICDu ++ matCCDu
def matUlcN : List ChildRow := matICDn ++ matCCDn

-- 1. Cohort cardinalities (254 treatment-naive human children)
theorem cohort_sizes :
    matICD.length = 143 ∧ matCD.length = 174 ∧ matUC.length = 38 ∧ matCtrl.length = 42 ∧
    matUlcY.length = 63 ∧ matUlcN.length = 111 ∧
    matCD.length + matUC.length + matCtrl.length = 254 := by
  decide

-- 2. Task 1: Crohn's Disease (174) vs Healthy Controls (42) -- beats ALL 5 published benchmarks
theorem cd_vs_ctrl_beats_all_5 :
    evalModel2U .rkrRISK6c matCD matCtrl = 13668 ∧
    evalModel2U .habermanRat matCD matCtrl < evalModel2U .rkrRISK6c matCD matCtrl ∧
    evalModel2U .habermanD2  matCD matCtrl < evalModel2U .rkrRISK6c matCD matCtrl ∧
    evalModel2U .habermanA1  matCD matCtrl < evalModel2U .rkrRISK6c matCD matCtrl ∧
    evalModel2U .s100a8      matCD matCtrl < evalModel2U .rkrRISK6c matCD matCtrl ∧
    evalModel2U .westOSM     matCD matCtrl < evalModel2U .rkrRISK6c matCD matCtrl := by
  decide

-- 3. Task 2: Ileal Crohn's (143) vs Healthy Controls (42) -- beats ALL 5 published benchmarks
theorem icd_vs_ctrl_beats_all_5 :
    evalModel2U .rkrRISK6c matICD matCtrl = 11378 ∧
    evalModel2U .habermanRat matICD matCtrl < evalModel2U .rkrRISK6c matICD matCtrl ∧
    evalModel2U .habermanD2  matICD matCtrl < evalModel2U .rkrRISK6c matICD matCtrl ∧
    evalModel2U .habermanA1  matICD matCtrl < evalModel2U .rkrRISK6c matICD matCtrl ∧
    evalModel2U .s100a8      matICD matCtrl < evalModel2U .rkrRISK6c matICD matCtrl ∧
    evalModel2U .westOSM     matICD matCtrl < evalModel2U .rkrRISK6c matICD matCtrl := by
  decide

-- 4. Task 3: Pediatric Differential Diagnosis CD (174) vs UC (38) -- beats ALL 5 published benchmarks
theorem cd_vs_uc_beats_all_5 :
    evalModel2U .rkrRISK6c matCD matUC = 11362 ∧
    evalModel2U .habermanRat matCD matUC < evalModel2U .rkrRISK6c matCD matUC ∧
    evalModel2U .habermanD2  matCD matUC < evalModel2U .rkrRISK6c matCD matUC ∧
    evalModel2U .habermanA1  matCD matUC < evalModel2U .rkrRISK6c matCD matUC ∧
    evalModel2U .s100a8      matCD matUC < evalModel2U .rkrRISK6c matCD matUC ∧
    evalModel2U .westOSM     matCD matUC < evalModel2U .rkrRISK6c matCD matUC := by
  decide

-- 5. Task 4: Deep Ileal Ulceration (63 Yes vs 111 No) -- beats ALL 5 published benchmarks
theorem deep_ulcer_beats_all_5 :
    evalModel2U .rkrRISK6c matUlcY matUlcN = 10192 ∧
    evalModel2U .habermanRat matUlcY matUlcN < evalModel2U .rkrRISK6c matUlcY matUlcN ∧
    evalModel2U .habermanD2  matUlcY matUlcN < evalModel2U .rkrRISK6c matUlcY matUlcN ∧
    evalModel2U .habermanA1  matUlcY matUlcN < evalModel2U .rkrRISK6c matUlcY matUlcN ∧
    evalModel2U .s100a8      matUlcY matUlcN < evalModel2U .rkrRISK6c matUlcY matUlcN ∧
    evalModel2U .westOSM     matUlcY matUlcN < evalModel2U .rkrRISK6c matUlcY matUlcN := by
  decide

end RKRCrohnsRISK

-- ============================================================================
-- MODULE 05_Adult_Mucosal_Healing
-- ============================================================================

/-
  RKR Medical — Self-Certifying Zero-Axiom Lean 4 Proof for Adult Crohn's / IBD Mucosal Healing
  Dataset: NCBI GEO GSE75214 (Vancamelbeke et al., Inflamm. Bowel Dis. 2017, GPL6244)
  Cohort: 194 human adult ileal and colonic mucosal biopsies
          - Ileal CD: 51 Active vs 16 Inactive (Mucosal Healing) vs 11 Ileal Controls
          - Colonic CD: 8 Active
          - Ulcerative Colitis: 74 Active vs 23 Inactive vs 11 Colonic Controls

  100% Self-Certifying: Lean 4 executes all 7 equal-weight models (0 fitted weights)
  directly on all 194 raw biopsy expression vectors (10^-3 log2 units) and proves all
  30-of-30 strict ROC-AUC inequalities by kernel reduction with zero axioms.

  Bare Lean 4 v4.33.1: no Mathlib, no sorry, no native_decide, zero warnings.
  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks LLP. MIT License.
-/


namespace RKRCrohnsMucosal

/-- 8-gene mucosal biopsy vector (10^-3 log2 units):
    g0:S100A8, g1:S100A9, g2:TREM1, g3:LCN2, g4:DUOX2, g5:OSM, g6:CHI3L1, g7:TIMP1 -/
structure BiopsyRow where
  g0 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  g4 : Int
  g5 : Int
  g6 : Int
  g7 : Int

inductive Model
  | rkrMUC5e
  | calp1
  | calp2
  | trem1
  | lcn2
  | duox2
  | osm

def scoreBiopsy (m : Model) (r : BiopsyRow) : Int :=
  match m with
  | .rkrMUC5e => r.g0 + r.g2 + r.g6 + r.g7 + r.g3
  | .calp1    => r.g0
  | .calp2    => r.g0 + r.g1
  | .trem1    => r.g2
  | .lcn2     => r.g3
  | .duox2    => r.g4
  | .osm      => r.g5

def pairPts (p n : Int) : Nat :=
  if p > n then 2 else if p == n then 1 else 0

def countVsNegs (p : Int) : List Int -> Nat
  | [] => 0
  | n :: ns => pairPts p n + countVsNegs p ns

def sumPosVsNegs : List Int -> List Int -> Nat
  | [], _ => 0
  | p :: ps, negs => countVsNegs p negs + sumPosVsNegs ps negs

def evalModel2U (m : Model) (posMat negMat : List BiopsyRow) : Nat :=
  sumPosVsNegs (posMat.map (scoreBiopsy m)) (negMat.map (scoreBiopsy m))

def matICDAct   : List BiopsyRow := [
    ⟨9478, 8291, 7529, 10988, 11576, 6822, 9049, 11383⟩,
    ⟨8536, 7561, 7531, 11203, 12136, 6456, 10692, 11705⟩,
    ⟨7371, 7101, 6137, 11024, 10570, 6228, 7534, 9208⟩,
    ⟨5978, 6548, 5566, 9821, 10386, 6191, 6029, 9261⟩,
    ⟨6479, 6819, 5737, 10366, 11099, 6134, 6160, 9204⟩,
    ⟨7368, 6969, 5927, 11238, 11471, 6359, 6873, 9407⟩,
    ⟨9153, 8038, 6844, 11475, 11666, 6299, 9479, 10498⟩,
    ⟨8988, 8193, 7197, 11672, 12506, 6854, 9825, 11047⟩,
    ⟨9035, 8004, 7421, 12397, 12907, 6708, 8026, 10708⟩,
    ⟨8925, 8026, 7727, 11370, 10746, 6998, 9393, 10507⟩,
    ⟨8592, 7650, 7109, 11182, 12083, 7403, 7236, 10039⟩,
    ⟨10153, 9088, 8377, 11731, 12316, 8279, 9028, 10820⟩,
    ⟨8789, 7909, 7025, 10423, 10506, 6812, 7401, 10295⟩,
    ⟨7254, 6989, 6155, 12194, 12483, 6324, 7979, 10904⟩,
    ⟨10065, 8825, 8257, 12095, 12887, 8114, 9797, 10832⟩,
    ⟨10038, 9189, 9200, 10837, 11279, 9158, 10243, 11628⟩,
    ⟨5282, 6417, 5500, 11120, 11107, 5978, 6198, 9805⟩,
    ⟨7365, 7034, 5803, 10610, 10829, 6306, 9946, 10580⟩,
    ⟨6645, 6798, 5620, 10374, 9604, 6112, 6035, 8730⟩,
    ⟨8272, 7569, 7387, 10275, 10297, 7464, 6926, 10427⟩,
    ⟨6163, 6866, 5667, 10367, 10284, 5781, 7335, 9156⟩,
    ⟨6084, 6509, 5565, 10058, 8551, 6059, 6208, 9619⟩,
    ⟨6388, 6856, 5792, 10618, 10392, 5815, 7127, 9309⟩,
    ⟨10780, 9746, 9024, 6409, 5523, 8807, 11726, 12169⟩,
    ⟨6759, 6762, 5800, 10324, 10064, 6106, 6492, 9312⟩,
    ⟨11412, 10507, 10921, 12519, 12440, 10585, 11333, 12139⟩,
    ⟨9773, 8670, 7285, 12163, 12794, 6965, 11142, 11613⟩,
    ⟨7920, 7315, 5963, 11095, 10709, 6337, 8364, 10019⟩,
    ⟨8359, 7296, 6090, 11491, 11975, 6251, 7719, 10179⟩,
    ⟨7484, 7144, 6128, 11572, 12665, 6413, 7868, 10445⟩,
    ⟨7455, 7347, 5983, 8433, 6438, 6213, 7298, 10571⟩,
    ⟨6778, 6798, 5841, 11124, 11483, 5902, 7458, 9786⟩,
    ⟨8104, 7497, 7018, 10733, 10037, 7123, 9669, 10943⟩,
    ⟨9808, 8607, 8137, 12456, 12038, 7225, 11228, 11495⟩,
    ⟨10658, 9350, 9123, 11956, 12406, 8332, 11636, 11859⟩,
    ⟨8703, 7756, 7415, 11317, 12182, 6317, 8197, 10598⟩,
    ⟨8313, 7352, 7120, 12446, 13147, 6922, 9216, 11391⟩,
    ⟨5064, 6061, 5543, 9338, 8747, 5863, 6085, 9379⟩,
    ⟨8676, 7765, 7131, 12243, 12468, 6662, 9015, 10798⟩,
    ⟨8879, 8217, 7676, 11041, 12062, 7112, 9654, 10628⟩,
    ⟨7824, 7605, 6236, 11273, 11396, 6476, 8762, 10701⟩,
    ⟨7918, 7323, 6438, 10830, 10013, 6594, 8196, 10932⟩,
    ⟨6144, 6751, 5390, 10059, 9166, 5749, 6165, 9712⟩,
    ⟨9227, 8132, 8313, 11543, 12449, 7569, 10115, 11730⟩,
    ⟨8920, 7808, 7835, 12066, 12681, 7313, 10891, 11604⟩,
    ⟨10435, 9484, 8744, 12156, 11610, 8486, 11724, 11987⟩,
    ⟨9357, 8220, 6568, 9622, 7667, 7136, 10074, 11285⟩,
    ⟨9694, 8454, 7610, 10513, 10036, 8191, 8458, 10128⟩,
    ⟨5348, 6305, 5475, 11256, 10229, 5884, 6372, 8870⟩,
    ⟨7969, 7217, 7754, 11681, 11367, 7376, 9755, 10574⟩,
    ⟨8734, 7947, 7153, 11307, 11905, 6425, 9909, 10959⟩
  ]
def matICDInact : List BiopsyRow := [
    ⟨5322, 6606, 5660, 9462, 10352, 6125, 6707, 10032⟩,
    ⟨6908, 7184, 6281, 10281, 10607, 6236, 7025, 8532⟩,
    ⟨7543, 7185, 6505, 11317, 11842, 6327, 8275, 10341⟩,
    ⟨7925, 7707, 6723, 11009, 11525, 6728, 8233, 10440⟩,
    ⟨7111, 7154, 5879, 10730, 11334, 6178, 8568, 9878⟩,
    ⟨8283, 7722, 6373, 11176, 11559, 6985, 6811, 9630⟩,
    ⟨4779, 6154, 5219, 9816, 7414, 5808, 5940, 8236⟩,
    ⟨4668, 6351, 5107, 7718, 5820, 5595, 5898, 8264⟩,
    ⟨6080, 6743, 5573, 11007, 10823, 5454, 6393, 9441⟩,
    ⟨7005, 7216, 5781, 11784, 11872, 6412, 6925, 9682⟩,
    ⟨4711, 6564, 5324, 8630, 6074, 5965, 5631, 8381⟩,
    ⟨8070, 7245, 6533, 10745, 10671, 6419, 7843, 9745⟩,
    ⟨6169, 6603, 5632, 8709, 8695, 5809, 6299, 8744⟩,
    ⟨7486, 7530, 6148, 11634, 12102, 5998, 8655, 10723⟩,
    ⟨5710, 6325, 5287, 10090, 10067, 5972, 5875, 8615⟩,
    ⟨4426, 6114, 5457, 10341, 8151, 6065, 5748, 8247⟩
  ]
def matICtrl    : List BiopsyRow := [
    ⟨5855, 6524, 5442, 8638, 8732, 6069, 7313, 9733⟩,
    ⟨5249, 6452, 5691, 7819, 6357, 6033, 7280, 8502⟩,
    ⟨5396, 6578, 5564, 9409, 8665, 6081, 6009, 8665⟩,
    ⟨5089, 6653, 5619, 8539, 6279, 5985, 5690, 8159⟩,
    ⟨5186, 6326, 5242, 6446, 5259, 5791, 5594, 8231⟩,
    ⟨6110, 6403, 5311, 6368, 6272, 5777, 5685, 8103⟩,
    ⟨5121, 6935, 5449, 7488, 5959, 6277, 6063, 8397⟩,
    ⟨4495, 6393, 5409, 7329, 5747, 5874, 6497, 9279⟩,
    ⟨5037, 6445, 5312, 7609, 5682, 5967, 5701, 8606⟩,
    ⟨4333, 6289, 5330, 6443, 5215, 5921, 6006, 8734⟩,
    ⟨6913, 6889, 5669, 6411, 5369, 6176, 6067, 9073⟩
  ]
def matCCDAct   : List BiopsyRow := [
    ⟨7609, 7685, 6254, 12381, 12712, 6261, 9841, 11388⟩,
    ⟨10775, 9545, 8024, 11683, 11828, 7959, 9051, 11493⟩,
    ⟨9090, 7884, 6273, 11929, 12546, 6481, 7574, 9496⟩,
    ⟨10604, 9512, 7327, 12320, 12608, 7240, 10728, 11709⟩,
    ⟨8220, 8017, 6286, 11255, 10422, 6513, 10616, 11319⟩,
    ⟨11798, 11168, 9800, 11741, 11800, 10221, 12001, 12301⟩,
    ⟨9024, 8177, 6448, 12131, 12340, 6332, 9382, 11415⟩,
    ⟨6787, 7532, 6045, 11358, 11030, 6007, 9639, 11039⟩
  ]
def matUCAct    : List BiopsyRow := [
    ⟨7748, 7846, 6511, 12173, 12875, 6643, 9303, 11709⟩,
    ⟨7157, 7882, 5631, 12235, 13042, 6290, 8144, 10999⟩,
    ⟨6058, 7389, 5593, 12173, 12638, 6381, 8143, 10233⟩,
    ⟨8293, 8364, 5913, 12609, 13151, 6273, 9815, 11872⟩,
    ⟨11432, 10738, 9526, 8145, 8077, 9428, 12462, 12366⟩,
    ⟨10253, 9530, 8518, 11226, 11855, 7853, 11851, 12070⟩,
    ⟨11439, 10759, 9452, 11908, 12497, 9824, 10410, 12061⟩,
    ⟨10403, 9891, 9126, 12040, 12861, 9871, 11081, 12044⟩,
    ⟨10968, 10296, 9723, 12233, 13179, 9636, 10316, 12023⟩,
    ⟨9771, 8707, 8329, 11324, 12003, 7927, 9406, 11792⟩,
    ⟨10728, 9881, 8486, 11719, 12075, 7831, 10370, 12706⟩,
    ⟨10733, 9838, 8160, 11689, 12346, 8055, 11100, 12232⟩,
    ⟨7750, 8534, 6375, 12653, 13049, 6481, 8652, 11357⟩,
    ⟨10203, 9435, 8225, 12365, 12957, 7951, 10813, 12007⟩,
    ⟨10665, 9839, 9355, 12406, 12825, 9618, 10026, 11985⟩,
    ⟨11452, 10850, 10042, 11721, 12232, 10436, 11420, 12225⟩,
    ⟨8364, 8893, 6883, 12408, 12848, 7324, 9216, 11600⟩,
    ⟨9567, 9130, 7902, 12160, 12799, 7801, 11054, 12084⟩,
    ⟨10245, 9384, 8237, 12223, 12693, 8554, 9456, 11889⟩,
    ⟨8582, 8971, 7005, 12458, 12948, 7812, 10104, 11445⟩,
    ⟨9211, 8671, 6648, 12177, 12557, 6759, 8349, 10950⟩,
    ⟨8305, 7899, 7047, 12376, 12875, 6859, 10074, 11393⟩,
    ⟨8713, 7950, 6990, 11546, 11806, 6514, 9952, 11290⟩,
    ⟨8872, 8630, 7046, 12455, 12561, 6781, 9230, 11518⟩,
    ⟨10364, 9075, 8485, 11431, 12248, 7970, 10881, 11822⟩,
    ⟨10084, 8700, 8324, 11957, 11957, 7508, 10761, 12350⟩,
    ⟨11559, 10188, 8228, 12032, 12095, 8389, 11440, 12265⟩,
    ⟨7562, 7752, 6239, 12216, 12524, 6012, 7682, 10942⟩,
    ⟨7936, 7311, 6245, 10440, 11828, 6223, 8511, 11106⟩,
    ⟨8381, 7594, 6443, 12088, 12135, 6550, 10615, 11688⟩,
    ⟨7623, 7806, 5700, 11854, 12369, 6161, 9038, 10770⟩,
    ⟨9270, 8800, 7057, 12215, 12758, 6750, 9943, 11543⟩,
    ⟨7541, 7685, 6069, 12198, 12832, 6470, 9634, 11141⟩,
    ⟨9648, 8677, 7895, 12455, 13394, 7328, 9764, 12233⟩,
    ⟨8587, 7855, 7329, 11621, 12357, 7097, 10618, 11840⟩,
    ⟨8169, 7819, 6721, 11932, 12798, 6324, 10825, 11704⟩,
    ⟨12356, 12213, 10447, 11657, 11200, 10588, 11777, 12524⟩,
    ⟨7470, 7759, 6331, 12316, 12938, 6299, 8502, 11442⟩,
    ⟨9134, 8242, 7589, 11833, 12579, 7409, 9663, 11521⟩,
    ⟨10246, 9240, 7609, 12168, 12715, 7071, 10627, 12202⟩,
    ⟨8089, 8086, 6454, 12287, 13109, 7208, 7377, 11270⟩,
    ⟨9443, 8404, 6671, 11845, 11809, 6462, 10823, 12233⟩,
    ⟨10980, 9492, 7918, 12344, 12059, 7059, 11435, 12388⟩,
    ⟨9168, 8168, 7265, 12085, 12565, 7060, 10175, 11343⟩,
    ⟨10863, 9919, 8768, 12340, 12847, 9437, 10328, 11928⟩,
    ⟨8206, 8244, 6613, 12457, 12551, 6213, 9816, 11515⟩,
    ⟨8540, 8503, 6053, 12257, 13036, 6787, 9318, 11689⟩,
    ⟨8371, 8368, 7359, 12653, 13395, 7512, 9015, 12107⟩,
    ⟨9603, 8903, 7618, 11870, 12867, 7389, 10749, 11903⟩,
    ⟨11274, 10598, 9084, 11287, 11403, 8836, 12296, 12567⟩,
    ⟨9254, 8755, 7231, 11176, 12202, 7489, 10193, 11744⟩,
    ⟨8477, 8544, 6295, 12324, 12820, 6586, 8940, 11494⟩,
    ⟨11745, 10853, 9780, 11964, 12445, 9567, 11289, 12556⟩,
    ⟨5204, 7053, 5465, 12240, 12537, 6201, 6899, 11253⟩,
    ⟨8226, 8307, 6156, 12692, 13201, 6098, 8949, 11389⟩,
    ⟨10542, 9003, 6506, 12380, 12086, 6448, 11707, 12056⟩,
    ⟨9579, 9182, 7888, 11945, 12541, 7904, 11213, 11828⟩,
    ⟨9547, 8632, 7534, 12363, 12051, 6928, 11338, 12063⟩,
    ⟨5263, 6869, 5624, 11275, 11262, 6044, 7902, 11125⟩,
    ⟨8630, 7896, 6461, 12668, 12809, 6598, 9578, 12128⟩,
    ⟨8879, 8330, 6756, 12110, 12757, 6445, 10392, 12053⟩,
    ⟨5521, 6727, 5287, 11862, 12397, 5924, 7800, 11410⟩,
    ⟨7163, 7346, 6024, 12271, 12452, 6412, 10841, 11940⟩,
    ⟨9133, 8658, 7467, 12392, 12815, 7302, 11402, 11930⟩,
    ⟨9576, 8570, 7447, 11469, 11997, 7744, 10193, 11392⟩,
    ⟨7824, 7890, 6900, 11948, 12787, 6966, 9080, 11334⟩,
    ⟨10765, 10071, 9256, 12059, 12720, 9858, 8757, 11376⟩,
    ⟨5941, 6760, 5730, 8445, 7007, 6180, 7571, 10789⟩,
    ⟨11838, 11625, 10428, 6836, 6001, 10792, 11773, 12867⟩,
    ⟨8654, 8416, 7314, 12055, 11835, 6573, 10888, 11757⟩,
    ⟨10721, 10103, 8818, 11739, 12178, 8652, 11709, 12494⟩,
    ⟨8069, 8057, 6789, 12455, 13086, 6681, 8793, 11964⟩,
    ⟨10556, 9500, 8066, 12028, 12423, 7324, 11163, 12095⟩,
    ⟨8380, 8086, 6975, 12228, 12877, 6589, 9886, 11795⟩
  ]
def matUCInact  : List BiopsyRow := [
    ⟨5369, 6438, 5325, 8459, 7368, 6023, 6206, 10100⟩,
    ⟨5508, 6570, 5438, 9923, 10543, 5928, 5932, 9695⟩,
    ⟨7418, 7212, 5537, 10949, 12264, 6005, 7219, 11051⟩,
    ⟨4905, 6405, 5195, 9052, 8830, 6008, 6455, 11210⟩,
    ⟨5348, 6381, 5560, 9546, 7761, 6363, 6122, 9875⟩,
    ⟨5180, 6283, 5472, 10443, 9593, 5890, 6217, 9999⟩,
    ⟨5112, 6498, 5191, 9970, 9686, 5702, 5736, 10706⟩,
    ⟨5078, 6683, 5363, 11227, 11442, 5946, 6446, 9409⟩,
    ⟨5186, 6565, 5378, 11709, 11984, 5910, 6482, 10974⟩,
    ⟨5046, 6422, 5562, 8466, 8319, 5811, 6011, 9496⟩,
    ⟨4904, 6291, 5143, 9789, 8759, 5948, 5719, 9911⟩,
    ⟨4546, 6201, 5559, 8938, 6031, 5966, 5711, 9460⟩,
    ⟨5036, 6339, 5451, 8623, 6033, 5768, 5918, 9843⟩,
    ⟨5013, 6640, 5336, 8803, 8992, 5897, 5709, 10255⟩,
    ⟨8017, 7214, 5875, 9986, 9614, 6436, 6512, 10401⟩,
    ⟨5344, 6561, 5330, 10322, 10736, 5875, 6184, 10806⟩,
    ⟨5155, 6670, 5407, 7620, 6349, 6301, 5966, 9410⟩,
    ⟨5341, 6754, 5282, 8013, 6406, 5599, 6024, 9261⟩,
    ⟨6320, 6385, 5165, 9478, 7524, 5896, 5908, 9750⟩,
    ⟨5018, 6410, 5405, 9080, 7481, 6118, 5694, 10090⟩,
    ⟨5357, 6422, 5551, 10516, 8036, 5966, 5688, 8868⟩,
    ⟨4487, 6374, 5440, 8730, 9737, 5987, 5941, 9973⟩,
    ⟨5587, 6561, 5356, 11042, 11587, 5821, 7513, 10679⟩
  ]
def matCCtrl    : List BiopsyRow := [
    ⟨4235, 6616, 5333, 9717, 10742, 6495, 5990, 9254⟩,
    ⟨5422, 6412, 5497, 10261, 9204, 6093, 7678, 10393⟩,
    ⟨4971, 6745, 5294, 7860, 6821, 6147, 6032, 7724⟩,
    ⟨5023, 6526, 5552, 7156, 7220, 6054, 6212, 8086⟩,
    ⟨4775, 6812, 5316, 9699, 9780, 6101, 6181, 8441⟩,
    ⟨5055, 6357, 5578, 7379, 6831, 5707, 5959, 7962⟩,
    ⟨4538, 6694, 5625, 7794, 8930, 6020, 5848, 9220⟩,
    ⟨4467, 6523, 5189, 8229, 6902, 6019, 5901, 8987⟩,
    ⟨5906, 6394, 5357, 6873, 4857, 5565, 5499, 9205⟩,
    ⟨5568, 6562, 5281, 9731, 8476, 6071, 6356, 8716⟩,
    ⟨5025, 6544, 5293, 7192, 7809, 5783, 5722, 8926⟩
  ]

def matIBDAct   : List BiopsyRow := matICDAct ++ matCCDAct ++ matUCAct
def matIBDInact : List BiopsyRow := matICDInact ++ matUCInact
def matAllCtrl  : List BiopsyRow := matICtrl ++ matCCtrl

theorem cohort_sizes :
    matICDAct.length = 51 ∧ matICDInact.length = 16 ∧ matICtrl.length = 11 ∧
    matCCDAct.length = 8 ∧ matUCAct.length = 74 ∧ matUCInact.length = 23 ∧ matCCtrl.length = 11 ∧
    matIBDAct.length + matIBDInact.length + matAllCtrl.length = 194 := by
  decide

theorem icd_active_vs_inactive_beats_all_6 :
    evalModel2U .rkrMUC5e matICDAct matICDInact = 1336 ∧
    evalModel2U .calp1 matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact ∧
    evalModel2U .calp2 matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact ∧
    evalModel2U .trem1 matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact ∧
    evalModel2U .lcn2  matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact ∧
    evalModel2U .duox2 matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact ∧
    evalModel2U .osm   matICDAct matICDInact < evalModel2U .rkrMUC5e matICDAct matICDInact := by
  decide

theorem icd_active_vs_ctrl_beats_all_6 :
    evalModel2U .rkrMUC5e matICDAct matICtrl = 1118 ∧
    evalModel2U .calp1 matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl ∧
    evalModel2U .calp2 matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl ∧
    evalModel2U .trem1 matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl ∧
    evalModel2U .lcn2  matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl ∧
    evalModel2U .duox2 matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl ∧
    evalModel2U .osm   matICDAct matICtrl < evalModel2U .rkrMUC5e matICDAct matICtrl := by
  decide

theorem ibd_active_vs_inactive_beats_all_6 :
    evalModel2U .rkrMUC5e matIBDAct matIBDInact = 9836 ∧
    evalModel2U .calp1 matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact ∧
    evalModel2U .calp2 matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact ∧
    evalModel2U .trem1 matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact ∧
    evalModel2U .lcn2  matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact ∧
    evalModel2U .duox2 matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact ∧
    evalModel2U .osm   matIBDAct matIBDInact < evalModel2U .rkrMUC5e matIBDAct matIBDInact := by
  decide

theorem ibd_active_vs_ctrl_beats_all_6 :
    evalModel2U .rkrMUC5e matIBDAct matAllCtrl = 5822 ∧
    evalModel2U .calp1 matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl ∧
    evalModel2U .calp2 matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl ∧
    evalModel2U .trem1 matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl ∧
    evalModel2U .lcn2  matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl ∧
    evalModel2U .duox2 matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl ∧
    evalModel2U .osm   matIBDAct matAllCtrl < evalModel2U .rkrMUC5e matIBDAct matAllCtrl := by
  decide

theorem uc_active_vs_inactive_beats_all_6 :
    evalModel2U .rkrMUC5e matUCAct matUCInact = 3390 ∧
    evalModel2U .calp1 matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact ∧
    evalModel2U .calp2 matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact ∧
    evalModel2U .trem1 matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact ∧
    evalModel2U .lcn2  matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact ∧
    evalModel2U .duox2 matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact ∧
    evalModel2U .osm   matUCAct matUCInact < evalModel2U .rkrMUC5e matUCAct matUCInact := by
  decide

end RKRCrohnsMucosal

-- ============================================================================
-- MODULE 06_Blood_Serum_Serology
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Human Blood Serum ELISA Serology for Crohn's Disease vs UC and non-IBD
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 210 serum samples, 67 unique subjects)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsSerology

/--
  One unique human subject from HMP2/IBDMDB serology (67 subjects: 32 CD, 14 UC, 21 non-IBD).
  grp: 2 = Crohn's Disease (CD), 1 = Ulcerative Colitis (UC), 0 = non-IBD control.
  b_* = baseline visit round(1000 * log10(1 + EU)), except panel = round(1000 * ASCA_Panel).
  m_* = longitudinal subject mean across all blood draws.
-/
structure SubjectSerology where
  grp    : Nat
  b_iga  : Int
  b_igg  : Int
  b_ompc : Int
  b_cbir : Int
  b_anca : Int
  b_pan  : Int
  m_iga  : Int
  m_igg  : Int
  m_ompc : Int
  m_cbir : Int
  m_anca : Int
  m_pan  : Int

def subjects : List SubjectSerology := [
  ⟨1, 301, 477, 778, 1398, 2100, 0, 201, 551, 752, 1544, 2012, 0⟩,
  ⟨2, 0, 477, 699, 1255, 903, 0, 0, 477, 699, 1255, 903, 0⟩,
  ⟨2, 0, 477, 602, 845, 1146, 0, 0, 477, 602, 845, 1146, 0⟩,
  ⟨2, 1699, 778, 903, 1398, 903, 1000, 1756, 843, 915, 1925, 1007, 1000⟩,
  ⟨2, 1792, 1633, 1079, 1763, 903, 1000, 1954, 1796, 1194, 1926, 1102, 1000⟩,
  ⟨2, 602, 0, 1204, 845, 1204, 0, 301, 0, 1075, 1024, 1220, 0⟩,
  ⟨2, 1279, 1763, 903, 845, 845, 1000, 1229, 1807, 797, 914, 731, 1000⟩,
  ⟨0, 0, 699, 778, 903, 903, 0, 100, 816, 742, 920, 901, 0⟩,
  ⟨0, 301, 301, 954, 1176, 699, 0, 201, 301, 878, 1043, 699, 0⟩,
  ⟨1, 0, 477, 1000, 1079, 1146, 0, 226, 508, 1071, 1150, 1166, 0⟩,
  ⟨0, 0, 0, 1362, 1230, 477, 0, 0, 0, 1090, 1211, 651, 0⟩,
  ⟨2, 1114, 1398, 1079, 1959, 954, 0, 896, 1231, 1260, 2126, 824, 0⟩,
  ⟨2, 477, 602, 903, 1176, 1857, 0, 345, 464, 975, 1283, 1876, 0⟩,
  ⟨0, 1114, 602, 1204, 1079, 954, 0, 1066, 667, 1245, 1094, 1037, 0⟩,
  ⟨2, 778, 903, 1176, 1204, 2176, 0, 657, 801, 1112, 1254, 2072, 0⟩,
  ⟨0, 301, 477, 903, 1176, 1041, 0, 360, 519, 1011, 1175, 881, 0⟩,
  ⟨1, 0, 301, 845, 845, 1544, 0, 0, 301, 779, 840, 1514, 0⟩,
  ⟨2, 1176, 1519, 954, 1255, 845, 0, 1335, 1673, 904, 1411, 1359, 800⟩,
  ⟨0, 0, 477, 699, 1079, 477, 0, 0, 360, 926, 1111, 678, 0⟩,
  ⟨0, 602, 1041, 954, 1591, 699, 0, 602, 888, 1084, 1541, 748, 0⟩,
  ⟨0, 301, 602, 778, 1477, 954, 0, 151, 602, 866, 1446, 929, 0⟩,
  ⟨1, 301, 699, 778, 1041, 1633, 0, 226, 775, 703, 1030, 1545, 0⟩,
  ⟨2, 1613, 1362, 1301, 1301, 845, 1000, 1673, 1471, 1290, 1358, 812, 1000⟩,
  ⟨2, 1447, 1146, 1041, 1230, 1041, 1000, 1406, 1210, 966, 1405, 881, 667⟩,
  ⟨2, 1462, 1342, 1146, 1146, 1000, 1000, 1435, 1425, 975, 1111, 911, 1000⟩,
  ⟨2, 301, 1114, 1000, 903, 1204, 0, 376, 1037, 913, 985, 1085, 0⟩,
  ⟨1, 0, 602, 778, 1204, 1041, 0, 75, 571, 878, 1108, 1167, 0⟩,
  ⟨2, 699, 778, 845, 1146, 1079, 0, 806, 853, 915, 1233, 1168, 0⟩,
  ⟨2, 301, 602, 1477, 1602, 778, 0, 433, 857, 1435, 1709, 1251, 0⟩,
  ⟨1, 0, 903, 1176, 1079, 1322, 0, 201, 979, 1043, 1067, 1302, 0⟩,
  ⟨1, 0, 0, 954, 845, 1114, 0, 0, 0, 727, 883, 1021, 0⟩,
  ⟨2, 903, 1301, 477, 1000, 1000, 0, 756, 1120, 635, 978, 820, 0⟩,
  ⟨1, 301, 602, 954, 1146, 1230, 0, 301, 540, 954, 1146, 1314, 0⟩,
  ⟨0, 602, 778, 1301, 1602, 1079, 0, 602, 778, 1301, 1602, 1079, 0⟩,
  ⟨2, 0, 477, 903, 1000, 1041, 0, 60, 371, 769, 999, 957, 0⟩,
  ⟨2, 1699, 1531, 1146, 1204, 778, 1000, 1734, 1247, 1088, 1143, 830, 1000⟩,
  ⟨2, 0, 477, 1301, 1653, 845, 0, 0, 477, 1301, 1708, 900, 0⟩,
  ⟨2, 301, 301, 1114, 1176, 954, 0, 241, 301, 1045, 1169, 900, 0⟩,
  ⟨1, 602, 602, 1000, 1146, 1681, 0, 301, 520, 839, 1151, 1578, 0⟩,
  ⟨2, 602, 1301, 1041, 1978, 845, 0, 540, 927, 960, 2006, 874, 0⟩,
  ⟨2, 301, 699, 1041, 1204, 903, 0, 371, 540, 988, 1088, 830, 0⟩,
  ⟨2, 301, 301, 1255, 1114, 845, 0, 301, 442, 1272, 1163, 1117, 0⟩,
  ⟨0, 301, 477, 1176, 954, 699, 0, 360, 318, 1176, 881, 693, 0⟩,
  ⟨0, 699, 954, 903, 1041, 954, 0, 699, 954, 903, 1041, 954, 0⟩,
  ⟨0, 0, 1041, 699, 1041, 954, 0, 201, 718, 767, 1067, 881, 0⟩,
  ⟨0, 301, 477, 1000, 1000, 602, 0, 151, 477, 923, 977, 651, 0⟩,
  ⟨0, 301, 301, 1041, 1462, 954, 0, 301, 301, 1041, 1462, 954, 0⟩,
  ⟨0, 301, 778, 845, 1000, 778, 0, 301, 866, 845, 1021, 812, 0⟩,
  ⟨1, 845, 0, 1204, 1176, 1204, 0, 1014, 1042, 1334, 1272, 1511, 0⟩,
  ⟨2, 1041, 0, 477, 1863, 845, 0, 870, 615, 477, 1677, 943, 0⟩,
  ⟨1, 301, 477, 778, 954, 1875, 0, 301, 628, 739, 1017, 1942, 0⟩,
  ⟨0, 301, 845, 954, 1000, 1176, 0, 360, 845, 901, 1082, 1155, 0⟩,
  ⟨0, 301, 903, 1114, 1279, 903, 0, 301, 884, 1102, 1364, 884, 0⟩,
  ⟨0, 0, 477, 602, 1519, 1362, 0, 0, 477, 602, 1503, 1370, 0⟩,
  ⟨2, 778, 1000, 1176, 1000, 1000, 0, 661, 894, 1135, 1026, 1011, 0⟩,
  ⟨2, 477, 903, 903, 954, 1000, 0, 477, 903, 903, 954, 1151, 0⟩,
  ⟨2, 903, 1114, 845, 1431, 2068, 0, 602, 1019, 748, 1279, 1720, 0⟩,
  ⟨1, 0, 0, 954, 1114, 2158, 0, 0, 0, 954, 1114, 2158, 0⟩,
  ⟨1, 0, 477, 778, 1255, 1204, 0, 0, 477, 841, 1309, 1326, 0⟩,
  ⟨0, 0, 301, 477, 1114, 903, 0, 0, 301, 477, 1114, 903, 0⟩,
  ⟨2, 602, 602, 699, 1000, 954, 0, 301, 540, 651, 1102, 954, 0⟩,
  ⟨0, 0, 477, 477, 903, 903, 0, 0, 477, 477, 903, 903, 0⟩,
  ⟨0, 0, 477, 1146, 1431, 1000, 0, 0, 389, 1146, 1561, 1021, 0⟩,
  ⟨2, 1799, 1623, 477, 1380, 1362, 1000, 1799, 1623, 477, 1380, 1362, 1000⟩,
  ⟨1, 301, 301, 778, 1000, 1204, 0, 100, 301, 752, 1100, 1308, 0⟩,
  ⟨2, 602, 1255, 1000, 1000, 954, 0, 724, 1454, 849, 1021, 900, 500⟩,
  ⟨2, 699, 1114, 903, 1114, 1041, 0, 233, 935, 816, 1114, 1041, 0⟩
]

/-- Exact integer 2 * Mann-Whitney U statistic for ROC-AUC without floating-point rounding. -/
def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : SubjectSerology -> Bool) (f : SubjectSerology -> Int) : List Int :=
  (subjects.filter pred).map f

def isCD (s : SubjectSerology) : Bool := s.grp == 2
def isUC (s : SubjectSerology) : Bool := s.grp == 1
def isNI (s : SubjectSerology) : Bool := s.grp == 0
def isIBD (s : SubjectSerology) : Bool := s.grp == 2 || s.grp == 1

/-- Equal-weight (+1 and -1) RKR blood serology models -/
def rkrCD4Base  (s : SubjectSerology) : Int := s.b_iga + s.b_igg + s.b_cbir - s.b_anca
def rkrCD4Mean  (s : SubjectSerology) : Int := s.m_iga + s.m_igg + s.m_cbir - s.m_anca
def rkrIBD3Base (s : SubjectSerology) : Int := s.b_iga + s.b_igg + s.b_anca
def rkrIBD3Mean (s : SubjectSerology) : Int := s.m_iga + s.m_igg + s.m_anca

/-- Cohort counts -/
theorem cohort_counts :
    subjects.length = 67 ∧
    (subjects.filter isCD).length = 32 ∧
    (subjects.filter isUC).length = 14 ∧
    (subjects.filter isNI).length = 21 := by
  decide

/-- Task 1: Baseline CD vs UC (Differential Diagnosis, denominator = 2 * 32 * 14 = 896) -/
theorem base_cd_vs_uc_sweep :
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) = 825 ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_anca)) (scoresWhere isUC (fun s => -s.b_anca)) ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => s.b_iga)) (scoresWhere isUC (fun s => s.b_iga)) ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => s.b_igg)) (scoresWhere isUC (fun s => s.b_igg)) ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => s.b_cbir)) (scoresWhere isUC (fun s => s.b_cbir)) ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => s.b_ompc)) (scoresWhere isUC (fun s => s.b_ompc)) ∧
    mw2 (scoresWhere isCD rkrCD4Base) (scoresWhere isUC rkrCD4Base) >
      mw2 (scoresWhere isCD (fun s => s.b_pan)) (scoresWhere isUC (fun s => s.b_pan)) := by
  decide

/-- Task 2: Longitudinal Mean CD vs UC (denominator = 896) -/
theorem mean_cd_vs_uc_sweep :
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) = 786 ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_anca)) (scoresWhere isUC (fun s => -s.m_anca)) ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_iga)) (scoresWhere isUC (fun s => s.m_iga)) ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_igg)) (scoresWhere isUC (fun s => s.m_igg)) ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_cbir)) (scoresWhere isUC (fun s => s.m_cbir)) ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_ompc)) (scoresWhere isUC (fun s => s.m_ompc)) ∧
    mw2 (scoresWhere isCD rkrCD4Mean) (scoresWhere isUC rkrCD4Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_pan)) (scoresWhere isUC (fun s => s.m_pan)) := by
  decide

/-- Task 3: Baseline CD vs non-IBD (denominator = 2 * 32 * 21 = 1344) -/
theorem base_cd_vs_nonibd_sweep :
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) = 1081 ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_iga)) (scoresWhere isNI (fun s => s.b_iga)) ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_igg)) (scoresWhere isNI (fun s => s.b_igg)) ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_anca)) (scoresWhere isNI (fun s => s.b_anca)) ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_pan)) (scoresWhere isNI (fun s => s.b_pan)) ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_ompc)) (scoresWhere isNI (fun s => s.b_ompc)) ∧
    mw2 (scoresWhere isCD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isCD (fun s => s.b_cbir)) (scoresWhere isNI (fun s => s.b_cbir)) := by
  decide

/-- Task 4: Baseline IBD vs non-IBD (denominator = 2 * 46 * 21 = 1932) -/
theorem base_ibd_vs_nonibd_sweep :
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) = 1479 ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_anca)) (scoresWhere isNI (fun s => s.b_anca)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_iga)) (scoresWhere isNI (fun s => s.b_iga)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_igg)) (scoresWhere isNI (fun s => s.b_igg)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_pan)) (scoresWhere isNI (fun s => s.b_pan)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_ompc)) (scoresWhere isNI (fun s => s.b_ompc)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Base) (scoresWhere isNI rkrIBD3Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_cbir)) (scoresWhere isNI (fun s => s.b_cbir)) := by
  decide

/-- Task 5: Longitudinal Mean CD vs non-IBD (denominator = 1344) -/
theorem mean_cd_vs_nonibd_sweep :
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) = 1081 ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_iga)) (scoresWhere isNI (fun s => s.m_iga)) ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_igg)) (scoresWhere isNI (fun s => s.m_igg)) ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_anca)) (scoresWhere isNI (fun s => s.m_anca)) ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_pan)) (scoresWhere isNI (fun s => s.m_pan)) ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_ompc)) (scoresWhere isNI (fun s => s.m_ompc)) ∧
    mw2 (scoresWhere isCD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_cbir)) (scoresWhere isNI (fun s => s.m_cbir)) := by
  decide

/-- Task 6: Longitudinal Mean IBD vs non-IBD (denominator = 1932) -/
theorem mean_ibd_vs_nonibd_sweep :
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) = 1503 ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_anca)) (scoresWhere isNI (fun s => s.m_anca)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_iga)) (scoresWhere isNI (fun s => s.m_iga)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_igg)) (scoresWhere isNI (fun s => s.m_igg)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_pan)) (scoresWhere isNI (fun s => s.m_pan)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_ompc)) (scoresWhere isNI (fun s => s.m_ompc)) ∧
    mw2 (scoresWhere isIBD rkrIBD3Mean) (scoresWhere isNI rkrIBD3Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_cbir)) (scoresWhere isNI (fun s => s.m_cbir)) := by
  decide


end RKRCrohnsSerology

-- ============================================================================
-- MODULE 07_Stool_Metaproteomics
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Human Stool Metaproteomics Enzyme Commission (EC) Biomarkers in Crohn's Disease & IBD
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 450 stool proteomes, 89 unique subjects)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsProteomics

/--
  One unique human subject from HMP2/IBDMDB stool proteomics (89 subjects: 39 CD, 26 UC, 24 non-IBD).
  grp: 2 = Crohn's Disease, 1 = Ulcerative Colitis, 0 = non-IBD control.
  b_* = baseline visit round(1000 * log10(1 + EC_abundance)).
  m_* = longitudinal subject mean across all stool proteomes.
  Enriched enzymes: gad (EC 4.1.1.15), gapdh (EC 1.2.1.12), uxua (EC 5.3.1.12), aspa (EC 4.3.1.1).
  Depleted enzymes: ppdk (EC 2.7.9.1), glts (EC 1.4.1.13), glga (EC 2.4.1.21), args (EC 6.3.4.5), glns (EC 6.3.1.2).
-/
structure SubjectProteome where
  grp     : Nat
  b_gad   : Int
  b_gapdh : Int
  b_uxua  : Int
  b_aspa  : Int
  b_ppdk  : Int
  b_glts  : Int
  b_glga  : Int
  b_args  : Int
  b_glns  : Int
  m_gad   : Int
  m_gapdh : Int
  m_uxua  : Int
  m_aspa  : Int
  m_ppdk  : Int
  m_glts  : Int
  m_glga  : Int
  m_args  : Int
  m_glns  : Int

def subjects : List SubjectProteome := [
  ⟨2, 0, 477, 1000, 0, 1041, 0, 0, 301, 0, 120, 771, 1085, 0, 909, 0, 156, 60, 0⟩,
  ⟨2, 0, 1079, 1322, 0, 301, 0, 0, 0, 0, 50, 1106, 1553, 0, 100, 0, 50, 80, 0⟩,
  ⟨1, 0, 699, 0, 0, 845, 301, 477, 0, 301, 116, 872, 993, 0, 1384, 468, 513, 367, 683⟩,
  ⟨1, 699, 1041, 1447, 0, 301, 0, 0, 0, 0, 116, 750, 931, 0, 469, 0, 0, 50, 50⟩,
  ⟨1, 301, 845, 477, 301, 602, 0, 0, 0, 301, 410, 1040, 984, 439, 775, 0, 100, 50, 360⟩,
  ⟨1, 0, 903, 1000, 0, 1146, 0, 699, 0, 0, 343, 785, 1013, 283, 1360, 296, 732, 259, 271⟩,
  ⟨2, 602, 477, 1255, 0, 699, 0, 0, 0, 0, 496, 700, 1247, 0, 663, 75, 75, 0, 75⟩,
  ⟨2, 0, 903, 845, 301, 301, 0, 0, 0, 0, 0, 1085, 470, 1053, 546, 120, 120, 0, 156⟩,
  ⟨2, 778, 1415, 1556, 301, 1591, 301, 301, 477, 602, 230, 1030, 873, 151, 1485, 151, 439, 535, 663⟩,
  ⟨1, 0, 845, 1255, 0, 1556, 0, 301, 301, 1041, 0, 609, 801, 0, 1560, 330, 397, 619, 1094⟩,
  ⟨2, 0, 1114, 1255, 0, 1079, 0, 0, 602, 0, 358, 675, 936, 0, 1204, 80, 467, 510, 251⟩,
  ⟨1, 0, 301, 477, 0, 1079, 301, 477, 0, 602, 0, 720, 467, 169, 1230, 120, 346, 311, 536⟩,
  ⟨1, 0, 699, 778, 0, 778, 0, 0, 0, 0, 0, 925, 828, 0, 1065, 50, 259, 246, 410⟩,
  ⟨2, 602, 301, 0, 699, 1431, 0, 778, 778, 778, 330, 725, 788, 333, 1228, 167, 567, 397, 339⟩,
  ⟨2, 477, 699, 1362, 0, 954, 0, 0, 0, 0, 111, 680, 766, 0, 1197, 0, 247, 232, 172⟩,
  ⟨0, 477, 1000, 1000, 0, 1568, 301, 0, 477, 477, 154, 629, 813, 0, 1336, 111, 365, 411, 451⟩,
  ⟨2, 0, 1146, 954, 0, 1114, 301, 0, 602, 477, 167, 774, 625, 0, 652, 180, 50, 180, 80⟩,
  ⟨2, 0, 301, 301, 0, 1146, 0, 301, 301, 477, 167, 601, 829, 0, 979, 0, 241, 251, 339⟩,
  ⟨1, 1462, 1699, 1114, 1114, 1851, 301, 602, 602, 954, 1068, 1259, 954, 371, 1765, 492, 715, 619, 551⟩,
  ⟨2, 0, 845, 301, 602, 0, 0, 0, 0, 0, 100, 951, 930, 661, 0, 0, 0, 0, 0⟩,
  ⟨1, 301, 1114, 1342, 0, 1716, 699, 845, 778, 301, 100, 1099, 1011, 159, 1554, 588, 781, 734, 736⟩,
  ⟨1, 1114, 1362, 1041, 0, 778, 0, 0, 301, 0, 893, 1126, 1251, 175, 966, 0, 239, 75, 195⟩,
  ⟨0, 0, 602, 602, 0, 602, 0, 0, 0, 0, 0, 460, 864, 0, 999, 0, 159, 159, 0⟩,
  ⟨1, 0, 477, 301, 0, 477, 0, 0, 0, 0, 340, 671, 823, 50, 863, 0, 289, 280, 350⟩,
  ⟨1, 301, 954, 1146, 0, 602, 0, 0, 0, 0, 201, 859, 1454, 0, 502, 0, 0, 0, 0⟩,
  ⟨2, 0, 1204, 1146, 301, 1114, 0, 0, 301, 699, 116, 688, 746, 267, 1491, 50, 431, 347, 604⟩,
  ⟨2, 0, 477, 477, 0, 602, 0, 0, 0, 0, 0, 467, 371, 181, 1082, 181, 276, 120, 276⟩,
  ⟨2, 954, 699, 954, 903, 301, 0, 0, 0, 0, 450, 656, 945, 151, 727, 0, 100, 100, 100⟩,
  ⟨2, 0, 845, 845, 699, 602, 0, 301, 301, 0, 241, 780, 783, 507, 447, 0, 100, 151, 50⟩,
  ⟨2, 602, 845, 0, 778, 0, 0, 0, 0, 0, 151, 688, 572, 230, 827, 50, 191, 280, 167⟩,
  ⟨2, 699, 1000, 1380, 0, 845, 0, 0, 0, 0, 511, 823, 895, 0, 1255, 120, 356, 120, 295⟩,
  ⟨0, 0, 301, 0, 477, 1041, 0, 0, 0, 0, 50, 663, 577, 280, 1224, 130, 510, 360, 374⟩,
  ⟨0, 0, 477, 699, 0, 1322, 301, 699, 477, 301, 0, 604, 484, 0, 1067, 50, 529, 303, 376⟩,
  ⟨1, 0, 699, 1204, 0, 903, 0, 0, 301, 0, 313, 622, 933, 0, 934, 0, 151, 410, 274⟩,
  ⟨0, 0, 477, 954, 0, 903, 301, 0, 477, 301, 0, 467, 459, 95, 849, 200, 301, 276, 451⟩,
  ⟨2, 301, 845, 845, 0, 1114, 0, 301, 0, 301, 50, 572, 411, 0, 1175, 0, 360, 0, 246⟩,
  ⟨2, 0, 845, 1398, 0, 845, 0, 0, 0, 301, 0, 680, 703, 0, 780, 151, 0, 151, 75⟩,
  ⟨0, 301, 602, 477, 0, 1342, 0, 301, 0, 0, 276, 596, 685, 120, 1199, 0, 311, 346, 156⟩,
  ⟨0, 0, 301, 0, 301, 602, 0, 0, 0, 0, 60, 464, 602, 216, 492, 140, 140, 181, 60⟩,
  ⟨1, 0, 778, 477, 301, 1663, 0, 477, 477, 699, 100, 981, 711, 151, 1408, 130, 593, 439, 522⟩,
  ⟨0, 954, 1000, 1114, 954, 1431, 602, 699, 0, 845, 239, 635, 705, 209, 1367, 251, 397, 130, 358⟩,
  ⟨0, 0, 602, 1342, 0, 1447, 0, 301, 301, 301, 310, 577, 946, 0, 1274, 196, 481, 416, 454⟩,
  ⟨0, 0, 1301, 602, 477, 1544, 0, 602, 602, 845, 151, 896, 629, 119, 1208, 0, 301, 270, 362⟩,
  ⟨1, 0, 477, 0, 0, 1301, 0, 477, 301, 301, 50, 830, 1215, 0, 627, 0, 246, 151, 180⟩,
  ⟨2, 301, 1230, 602, 699, 1785, 602, 845, 301, 301, 120, 1273, 748, 348, 1409, 301, 350, 156, 301⟩,
  ⟨2, 0, 0, 0, 301, 477, 0, 0, 0, 0, 0, 470, 348, 60, 1359, 156, 435, 320, 527⟩,
  ⟨2, 0, 301, 0, 602, 1342, 477, 477, 301, 1114, 216, 556, 545, 120, 1109, 191, 416, 350, 414⟩,
  ⟨1, 0, 477, 0, 477, 1079, 0, 0, 0, 0, 526, 908, 878, 111, 966, 0, 43, 0, 283⟩,
  ⟨1, 699, 1146, 1146, 0, 1591, 301, 301, 0, 301, 588, 1304, 996, 0, 1145, 151, 151, 0, 151⟩,
  ⟨1, 0, 1000, 954, 903, 1462, 301, 301, 301, 602, 0, 752, 678, 502, 1388, 201, 434, 333, 534⟩,
  ⟨0, 0, 602, 1342, 0, 1079, 0, 0, 301, 0, 0, 360, 749, 0, 1075, 0, 201, 201, 159⟩,
  ⟨2, 0, 699, 0, 301, 1431, 0, 0, 845, 301, 120, 661, 879, 181, 1073, 0, 181, 410, 276⟩,
  ⟨2, 0, 477, 477, 0, 477, 0, 0, 301, 0, 80, 737, 801, 80, 692, 0, 0, 267, 0⟩,
  ⟨2, 0, 778, 1041, 0, 954, 0, 301, 0, 477, 0, 910, 759, 0, 1331, 151, 540, 349, 588⟩,
  ⟨2, 602, 845, 954, 0, 1568, 477, 954, 477, 477, 351, 935, 1320, 0, 1574, 180, 743, 521, 728⟩,
  ⟨1, 301, 699, 602, 0, 301, 0, 0, 0, 0, 75, 520, 815, 0, 867, 75, 294, 325, 211⟩,
  ⟨2, 0, 778, 1114, 0, 1690, 0, 778, 301, 602, 140, 929, 772, 0, 1338, 216, 505, 381, 421⟩,
  ⟨2, 301, 699, 1255, 0, 1079, 0, 477, 301, 301, 60, 680, 1088, 350, 1303, 0, 396, 216, 396⟩,
  ⟨2, 602, 1505, 1230, 954, 0, 0, 0, 0, 699, 181, 672, 675, 724, 301, 0, 0, 0, 140⟩,
  ⟨0, 301, 301, 1079, 0, 1556, 301, 477, 699, 477, 120, 421, 648, 0, 1549, 216, 540, 680, 590⟩,
  ⟨0, 301, 1000, 1505, 0, 699, 0, 0, 0, 1041, 50, 1132, 1310, 0, 784, 50, 0, 0, 274⟩,
  ⟨0, 0, 778, 903, 0, 1568, 477, 778, 602, 301, 0, 889, 777, 0, 1722, 496, 975, 914, 464⟩,
  ⟨2, 602, 903, 1255, 301, 1230, 0, 301, 301, 477, 724, 753, 1373, 151, 1038, 0, 151, 151, 239⟩,
  ⟨0, 0, 301, 301, 0, 1833, 602, 1041, 1114, 1041, 0, 339, 460, 0, 1754, 521, 813, 736, 931⟩,
  ⟨2, 301, 301, 845, 0, 301, 0, 0, 0, 0, 195, 512, 1050, 75, 820, 0, 226, 239, 0⟩,
  ⟨1, 0, 602, 1204, 0, 477, 0, 0, 301, 954, 239, 420, 834, 0, 525, 0, 0, 75, 314⟩,
  ⟨0, 301, 1176, 1204, 0, 1771, 301, 778, 477, 954, 100, 744, 768, 0, 1590, 230, 447, 426, 729⟩,
  ⟨0, 0, 845, 845, 0, 1672, 301, 845, 1041, 954, 0, 731, 633, 0, 1415, 201, 501, 404, 548⟩,
  ⟨1, 0, 903, 954, 0, 1881, 301, 602, 1000, 477, 0, 690, 566, 0, 1359, 216, 432, 200, 276⟩,
  ⟨2, 0, 699, 602, 0, 301, 0, 0, 0, 301, 0, 451, 998, 0, 530, 60, 95, 140, 120⟩,
  ⟨1, 602, 1146, 699, 301, 0, 0, 0, 0, 0, 217, 721, 627, 180, 631, 50, 80, 296, 151⟩,
  ⟨0, 778, 845, 1041, 0, 1820, 477, 778, 602, 301, 476, 798, 890, 0, 1099, 95, 311, 350, 350⟩,
  ⟨0, 0, 301, 0, 0, 699, 0, 301, 0, 602, 100, 997, 890, 0, 1178, 80, 471, 389, 572⟩,
  ⟨0, 0, 602, 0, 0, 1613, 477, 699, 301, 778, 0, 663, 975, 0, 1564, 119, 476, 464, 564⟩,
  ⟨0, 0, 602, 301, 301, 1914, 477, 903, 1000, 1204, 120, 807, 922, 60, 1625, 407, 781, 702, 743⟩,
  ⟨2, 1041, 477, 1505, 0, 1477, 0, 602, 301, 0, 370, 665, 1031, 0, 1377, 0, 471, 367, 217⟩,
  ⟨2, 1708, 1519, 1591, 1415, 699, 0, 0, 0, 602, 577, 905, 1112, 429, 824, 0, 75, 151, 226⟩,
  ⟨1, 0, 778, 699, 0, 1914, 477, 778, 1079, 903, 0, 778, 699, 0, 1914, 477, 778, 1079, 903⟩,
  ⟨2, 699, 1000, 1204, 0, 1322, 0, 301, 0, 0, 140, 702, 806, 60, 1457, 60, 467, 289, 356⟩,
  ⟨2, 0, 602, 1255, 0, 778, 0, 0, 0, 0, 43, 606, 1113, 0, 586, 43, 279, 86, 111⟩,
  ⟨2, 0, 954, 0, 0, 1342, 0, 0, 0, 477, 180, 669, 529, 50, 1221, 50, 330, 201, 180⟩,
  ⟨1, 0, 477, 1415, 0, 1041, 0, 0, 477, 0, 0, 716, 1247, 151, 1410, 151, 477, 389, 301⟩,
  ⟨1, 602, 699, 1114, 0, 1176, 301, 778, 699, 0, 151, 333, 466, 0, 964, 50, 330, 347, 201⟩,
  ⟨0, 0, 845, 1279, 0, 1623, 699, 1000, 845, 903, 0, 812, 527, 100, 1610, 593, 905, 764, 820⟩,
  ⟨2, 0, 1322, 0, 602, 1643, 0, 477, 778, 778, 220, 856, 758, 100, 874, 0, 209, 130, 230⟩,
  ⟨0, 0, 954, 602, 0, 1982, 477, 903, 1000, 1000, 195, 890, 933, 75, 1931, 413, 828, 1025, 790⟩,
  ⟨0, 301, 778, 602, 1000, 1146, 477, 477, 0, 602, 100, 754, 621, 367, 1207, 276, 310, 401, 317⟩,
  ⟨2, 602, 1491, 1398, 1000, 0, 0, 0, 301, 1114, 201, 1000, 963, 559, 80, 50, 50, 50, 186⟩,
  ⟨1, 0, 602, 1322, 0, 477, 0, 0, 301, 301, 0, 460, 600, 0, 713, 0, 100, 301, 259⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : SubjectProteome -> Bool) (f : SubjectProteome -> Int) : List Int :=
  (subjects.filter pred).map f

def isCD  (s : SubjectProteome) : Bool := s.grp == 2
def isNI  (s : SubjectProteome) : Bool := s.grp == 0
def isIBD (s : SubjectProteome) : Bool := s.grp == 2 || s.grp == 1

/-- Equal-weight RKR-PROT9 stool enzyme balance score (zero fitted weights) -/
def rkrProt9Base (s : SubjectProteome) : Int :=
  s.b_gad + s.b_gapdh + s.b_uxua + s.b_aspa - s.b_ppdk - s.b_glts - s.b_glga - s.b_args - s.b_glns

def rkrProt9Mean (s : SubjectProteome) : Int :=
  s.m_gad + s.m_gapdh + s.m_uxua + s.m_aspa - s.m_ppdk - s.m_glts - s.m_glga - s.m_args - s.m_glns

theorem cohort_counts :
    subjects.length = 89 ∧
    (subjects.filter isCD).length = 39 ∧
    (subjects.filter isIBD).length = 65 ∧
    (subjects.filter isNI).length = 24 := by
  decide

theorem base_cd_sweep :
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) = 1518 ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_ppdk)) (scoresWhere isNI (fun s => -s.b_ppdk)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_glts)) (scoresWhere isNI (fun s => -s.b_glts)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_glga)) (scoresWhere isNI (fun s => -s.b_glga)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_args)) (scoresWhere isNI (fun s => -s.b_args)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => -s.b_glns)) (scoresWhere isNI (fun s => -s.b_glns)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => s.b_gad)) (scoresWhere isNI (fun s => s.b_gad)) ∧
    mw2 (scoresWhere isCD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isCD (fun s => s.b_gapdh)) (scoresWhere isNI (fun s => s.b_gapdh)) := by
  decide

theorem base_ibd_sweep :
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) = 2432 ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => -s.b_ppdk)) (scoresWhere isNI (fun s => -s.b_ppdk)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => -s.b_glts)) (scoresWhere isNI (fun s => -s.b_glts)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => -s.b_glga)) (scoresWhere isNI (fun s => -s.b_glga)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => -s.b_args)) (scoresWhere isNI (fun s => -s.b_args)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => -s.b_glns)) (scoresWhere isNI (fun s => -s.b_glns)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_gad)) (scoresWhere isNI (fun s => s.b_gad)) ∧
    mw2 (scoresWhere isIBD rkrProt9Base) (scoresWhere isNI rkrProt9Base) >
      mw2 (scoresWhere isIBD (fun s => s.b_gapdh)) (scoresWhere isNI (fun s => s.b_gapdh)) := by
  decide

theorem mean_cd_sweep :
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) = 1504 ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_ppdk)) (scoresWhere isNI (fun s => -s.m_ppdk)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_glts)) (scoresWhere isNI (fun s => -s.m_glts)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_glga)) (scoresWhere isNI (fun s => -s.m_glga)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_args)) (scoresWhere isNI (fun s => -s.m_args)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => -s.m_glns)) (scoresWhere isNI (fun s => -s.m_glns)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_gad)) (scoresWhere isNI (fun s => s.m_gad)) ∧
    mw2 (scoresWhere isCD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isCD (fun s => s.m_gapdh)) (scoresWhere isNI (fun s => s.m_gapdh)) := by
  decide

theorem mean_ibd_sweep :
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) = 2390 ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => -s.m_ppdk)) (scoresWhere isNI (fun s => -s.m_ppdk)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => -s.m_glts)) (scoresWhere isNI (fun s => -s.m_glts)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => -s.m_glga)) (scoresWhere isNI (fun s => -s.m_glga)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => -s.m_args)) (scoresWhere isNI (fun s => -s.m_args)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => -s.m_glns)) (scoresWhere isNI (fun s => -s.m_glns)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_gad)) (scoresWhere isNI (fun s => s.m_gad)) ∧
    mw2 (scoresWhere isIBD rkrProt9Mean) (scoresWhere isNI rkrProt9Mean) >
      mw2 (scoresWhere isIBD (fun s => s.m_gapdh)) (scoresWhere isNI (fun s => s.m_gapdh)) := by
  decide


end RKRCrohnsProteomics

-- ============================================================================
-- MODULE 08_LCMS_Stool_Metabolomics
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Human Stool LC-MS Metabolomics Biomarkers in Crohn's Disease & IBD
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 546 LC-MS stool profiles, 106 unique subjects)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsMetabolomics

/--
  One unique human subject from HMP2/IBDMDB LC-MS stool metabolomics (106 subjects: 50 CD, 30 UC, 26 non-IBD).
  grp: 2 = Crohn's Disease, 1 = Ulcerative Colitis, 0 = non-IBD control.
  b_* = baseline visit round(1000 * log10(1 + peak_intensity)).
  m_* = longitudinal subject mean across all LC-MS stool profiles.
  Enriched (+1): adr (adrenate), ara (arachidonate), ce (C18:2 CE), cer (C24:1 ceramide), carn (C4 carnitine).
  Depleted (-1): cap (caproate), nic (nicotinate).
  Additional canonical baselines: uro (urobilin), chol (cholate), deox (deoxycholate), but (butyrate), lpc (C18:1 LPC).
-/
structure SubjectMetabolome where
  grp    : Nat
  b_adr  : Int
  b_ara  : Int
  b_ce   : Int
  b_cer  : Int
  b_carn : Int
  b_cap  : Int
  b_nic  : Int
  b_uro  : Int
  b_chol : Int
  b_deox : Int
  b_but  : Int
  b_lpc  : Int
  m_adr  : Int
  m_ara  : Int
  m_ce   : Int
  m_cer  : Int
  m_carn : Int
  m_cap  : Int
  m_nic  : Int
  m_uro  : Int
  m_chol : Int
  m_deox : Int
  m_but  : Int
  m_lpc  : Int

def subjects : List SubjectMetabolome := [
  ⟨2, 6855, 7217, 6682, 5332, 0, 3341, 5707, 4044, 7190, 8098, 6753, 5657, 6461, 6906, 6447, 5063, 0, 3137, 5477, 5474, 7030, 8199, 6436, 3849⟩,
  ⟨2, 7061, 7657, 6325, 6364, 6445, 1462, 5237, 3076, 8101, 6772, 6162, 6601, 6787, 7610, 6740, 6088, 2205, 2021, 5257, 1720, 7540, 7945, 6387, 5272⟩,
  ⟨1, 6604, 7042, 5784, 5696, 6361, 2889, 5647, 5796, 6831, 7860, 6637, 6061, 6597, 7213, 6058, 5575, 5170, 3470, 5708, 6637, 6959, 7868, 6647, 5603⟩,
  ⟨1, 6415, 7041, 6088, 5496, 0, 2735, 5551, 5435, 7218, 8034, 6837, 5321, 6576, 7245, 6054, 5551, 2838, 2843, 5414, 6309, 6841, 7919, 6653, 4499⟩,
  ⟨1, 6546, 6864, 6477, 5615, 0, 4121, 5272, 7757, 6684, 7907, 6752, 5635, 6728, 7005, 6513, 5878, 2589, 4200, 5343, 6711, 6962, 7993, 6548, 5597⟩,
  ⟨1, 6632, 7041, 5713, 5877, 6817, 2628, 5683, 5257, 7194, 7857, 7219, 5840, 6290, 6947, 5825, 5809, 5682, 2784, 5644, 5165, 6920, 7794, 6750, 5880⟩,
  ⟨2, 6901, 7236, 7208, 5990, 7095, 3470, 5647, 6600, 6470, 7958, 6782, 5592, 6857, 7245, 7178, 5899, 1774, 3371, 5494, 5908, 6760, 7945, 6697, 4276⟩,
  ⟨2, 6428, 7487, 5753, 4819, 6959, 1204, 5346, 4262, 8046, 6823, 6851, 5938, 7022, 7738, 6014, 5933, 7998, 2076, 5328, 4773, 8258, 6942, 6435, 6446⟩,
  ⟨2, 6375, 6783, 5256, 5828, 6924, 5373, 6109, 7132, 6817, 7888, 7248, 5316, 6119, 6741, 5846, 5745, 3422, 4908, 5846, 6980, 7019, 7876, 6845, 5358⟩,
  ⟨1, 6897, 7941, 6282, 6060, 6522, 5300, 5407, 6266, 8033, 8350, 7224, 6008, 6862, 7942, 6074, 6000, 4070, 4602, 5563, 6135, 7887, 8354, 7394, 6303⟩,
  ⟨2, 6441, 6947, 6171, 5881, 0, 2931, 5018, 5180, 7335, 7683, 7002, 5498, 5947, 6562, 5976, 5825, 0, 3008, 4975, 5690, 6582, 7627, 6258, 3487⟩,
  ⟨1, 6519, 6960, 5865, 5528, 7114, 3062, 5771, 3511, 7041, 7716, 6472, 6829, 6720, 7342, 6440, 5945, 5894, 3277, 5434, 5280, 6855, 7818, 6567, 7034⟩,
  ⟨1, 6782, 6930, 6643, 6112, 0, 2763, 5146, 2563, 6231, 7777, 6200, 5861, 6431, 6715, 6407, 5342, 0, 3506, 4785, 4596, 6894, 7863, 6178, 5173⟩,
  ⟨2, 6166, 6831, 6566, 5579, 6585, 4705, 5402, 6402, 6102, 7460, 6667, 6429, 6914, 7520, 6962, 6288, 7678, 3886, 5388, 4857, 7239, 6752, 6837, 6930⟩,
  ⟨2, 6855, 7752, 5947, 6115, 6226, 3014, 5401, 5499, 7524, 7668, 6910, 5467, 6566, 7155, 6096, 5798, 6700, 3502, 5330, 4226, 7402, 7240, 6455, 5415⟩,
  ⟨2, 6274, 6980, 6519, 5350, 6642, 5302, 5600, 8017, 6762, 8245, 6705, 6197, 6201, 6675, 5899, 5026, 1660, 5346, 5855, 7822, 6816, 8197, 6726, 5696⟩,
  ⟨0, 5621, 6450, 5299, 5110, 0, 3424, 5813, 7463, 6544, 7989, 6452, 0, 6053, 6676, 5797, 5675, 0, 3212, 5820, 7488, 6554, 7840, 6913, 4288⟩,
  ⟨2, 6993, 7662, 6622, 5859, 0, 4455, 5526, 5299, 7927, 8553, 6586, 0, 7008, 7551, 6349, 5920, 2771, 4354, 5493, 5040, 7951, 8499, 6773, 2942⟩,
  ⟨2, 7245, 7371, 6258, 5410, 0, 3146, 6007, 5743, 6317, 7320, 6707, 3229, 6740, 7103, 6207, 6094, 3410, 3141, 5704, 4302, 6643, 7802, 6603, 5386⟩,
  ⟨2, 6359, 7357, 6960, 6310, 7531, 2533, 6017, 5907, 7245, 8001, 7075, 5680, 6395, 7238, 6668, 6022, 2930, 3558, 6000, 6495, 7004, 7993, 6730, 5126⟩,
  ⟨1, 7024, 7422, 6757, 6242, 6787, 3472, 6002, 7278, 6744, 8161, 6829, 7088, 6594, 6952, 6293, 5380, 2262, 3380, 5971, 7460, 6752, 8046, 6667, 3702⟩,
  ⟨2, 6758, 7500, 6366, 6197, 8341, 0, 5133, 3852, 8297, 7053, 6240, 6848, 6949, 7650, 6755, 6197, 8586, 466, 4853, 3731, 8404, 7079, 6520, 6787⟩,
  ⟨2, 4850, 6113, 5646, 4653, 0, 4213, 5659, 4024, 6746, 7883, 6844, 0, 5373, 6268, 5811, 5073, 0, 3857, 5260, 3048, 6891, 7899, 6671, 1423⟩,
  ⟨1, 5936, 6421, 6035, 5927, 0, 4957, 5386, 7467, 6597, 8014, 6679, 5152, 5777, 6255, 5586, 5017, 0, 4876, 5028, 7377, 6744, 8043, 6638, 4924⟩,
  ⟨1, 6256, 7494, 6880, 5420, 7551, 2516, 5122, 2881, 8006, 7986, 6980, 6420, 6558, 7242, 6316, 5684, 5420, 2331, 5406, 3253, 7249, 7451, 6527, 5512⟩,
  ⟨2, 6581, 7334, 6412, 6051, 7207, 0, 5149, 5717, 6130, 7540, 6800, 6703, 6111, 6806, 5851, 5539, 2761, 2046, 5113, 5332, 6251, 7564, 6778, 5803⟩,
  ⟨1, 6378, 6948, 6628, 5775, 0, 1672, 5314, 7053, 6703, 7757, 6370, 4991, 5990, 6819, 5927, 5563, 4387, 1998, 4933, 5999, 6833, 7792, 6523, 4583⟩,
  ⟨2, 6773, 7387, 6421, 6182, 7648, 2210, 5252, 5567, 7866, 5958, 6675, 6857, 6578, 7064, 6301, 5798, 6756, 2741, 5683, 5476, 7873, 6372, 6796, 5860⟩,
  ⟨1, 7690, 8239, 6879, 6903, 6663, 2373, 5494, 4808, 7057, 6368, 5959, 6104, 6770, 7291, 6470, 6220, 3871, 2255, 4896, 4619, 7501, 6235, 6403, 2165⟩,
  ⟨2, 6930, 7372, 6692, 6704, 6745, 3332, 5144, 6553, 6753, 8143, 6542, 5023, 5875, 6549, 6243, 6353, 2608, 3234, 5489, 7169, 6752, 7964, 6399, 5086⟩,
  ⟨2, 6204, 6692, 6204, 6124, 0, 2898, 6393, 5693, 7433, 7581, 7035, 5298, 6242, 6962, 6314, 6103, 3095, 2675, 6070, 7063, 6950, 7716, 6678, 5730⟩,
  ⟨2, 7314, 7974, 6091, 5207, 8476, 3984, 5067, 2975, 7937, 7495, 6652, 7647, 7065, 7639, 6827, 6074, 7663, 4276, 5483, 4143, 7954, 7870, 6626, 7048⟩,
  ⟨2, 7104, 7104, 6397, 5899, 7659, 2182, 5798, 2471, 7507, 8073, 6741, 6260, 6824, 6935, 6463, 5945, 2249, 1681, 5691, 3837, 7519, 7402, 6401, 3664⟩,
  ⟨2, 7979, 8519, 6443, 6207, 8765, 2083, 4457, 3902, 7339, 5952, 4510, 7902, 7013, 7656, 6247, 6179, 5403, 2446, 5526, 3407, 7456, 6745, 6064, 6499⟩,
  ⟨2, 7462, 7684, 7209, 6375, 7201, 3141, 5953, 6219, 6780, 8105, 6498, 7145, 6946, 7286, 6776, 6271, 2748, 3108, 5687, 6130, 6897, 7933, 6635, 6258⟩,
  ⟨0, 6164, 6557, 5632, 5779, 0, 4633, 5574, 5020, 6444, 7927, 6550, 0, 5500, 6295, 5766, 5347, 0, 4928, 5488, 6709, 6364, 7690, 6804, 645⟩,
  ⟨0, 6364, 6734, 6015, 6253, 0, 2892, 5605, 5124, 6761, 7966, 6295, 5681, 5786, 6513, 5643, 5072, 5475, 3341, 5461, 5483, 6724, 7779, 6462, 4066⟩,
  ⟨1, 6517, 7134, 5521, 5854, 6717, 1869, 5233, 6182, 6319, 7248, 6690, 6391, 6493, 7195, 6135, 5691, 6900, 1601, 5367, 5321, 6680, 7576, 6653, 6107⟩,
  ⟨0, 6281, 6526, 5061, 5740, 0, 3207, 6001, 7101, 6391, 7867, 6823, 4361, 6118, 6817, 5370, 5326, 0, 3572, 6213, 6980, 6713, 7724, 7048, 4902⟩,
  ⟨2, 6150, 6666, 5695, 5171, 7420, 3460, 5976, 6152, 7085, 7924, 6863, 5304, 6453, 6974, 5773, 5149, 7563, 2575, 5457, 4818, 7563, 7877, 6964, 5770⟩,
  ⟨2, 7067, 7469, 6653, 6234, 6301, 1301, 6307, 6653, 6650, 7988, 6871, 6652, 7017, 7646, 7079, 5954, 8171, 1891, 5468, 4165, 7753, 7320, 6541, 6920⟩,
  ⟨0, 6211, 6923, 6586, 5736, 0, 3014, 5995, 7318, 7030, 7959, 6549, 5040, 6384, 6993, 6398, 5826, 3292, 2680, 5957, 5729, 6749, 7815, 6558, 5687⟩,
  ⟨2, 7831, 7414, 6545, 7326, 0, 0, 5783, 2835, 6952, 7936, 6824, 6272, 7198, 7526, 6005, 6330, 3783, 955, 5472, 3788, 7706, 8179, 6383, 6236⟩,
  ⟨0, 6699, 7235, 6624, 5870, 7678, 1255, 5276, 2757, 8063, 7474, 6310, 5681, 6599, 6976, 6284, 5868, 6861, 3902, 5427, 3623, 8046, 7107, 6516, 5317⟩,
  ⟨1, 7199, 7870, 6761, 5950, 7867, 3693, 5145, 6654, 6731, 7651, 6169, 7407, 6698, 7303, 6685, 6170, 6911, 3237, 5248, 6470, 6956, 7460, 6544, 6182⟩,
  ⟨2, 7013, 7211, 6819, 6684, 0, 3195, 5761, 6927, 6956, 8195, 6709, 5526, 6956, 7160, 6738, 6730, 0, 3067, 5813, 6478, 6957, 8049, 6870, 5065⟩,
  ⟨0, 6741, 6700, 6131, 5570, 0, 4487, 5224, 6909, 6724, 7981, 6788, 0, 5959, 6555, 6142, 5314, 1238, 3943, 5632, 7369, 6580, 7951, 6672, 2736⟩,
  ⟨0, 6658, 7088, 6179, 5822, 0, 2698, 6073, 4928, 7302, 7735, 7120, 5657, 6247, 6935, 6086, 6159, 2553, 3253, 6164, 6829, 7039, 7730, 6980, 5181⟩,
  ⟨0, 5484, 6242, 5525, 4606, 0, 3496, 5386, 5267, 5830, 7022, 5889, 0, 5429, 6271, 5576, 4730, 0, 2862, 5078, 6199, 6457, 7532, 5857, 2081⟩,
  ⟨1, 6720, 8191, 6385, 6130, 0, 4614, 5382, 6528, 6839, 7871, 6666, 6006, 6689, 7297, 6668, 5886, 2600, 3465, 5120, 6074, 6743, 7913, 6520, 5377⟩,
  ⟨2, 7159, 7412, 7056, 7134, 6452, 3276, 6293, 7963, 7913, 8303, 7083, 6987, 6821, 7175, 7007, 6963, 2151, 3374, 6280, 7669, 7253, 8184, 6891, 6348⟩,
  ⟨2, 6689, 6425, 6843, 6350, 8575, 0, 5523, 4323, 8123, 5959, 6344, 5184, 6806, 6996, 6657, 6263, 6412, 601, 5600, 4367, 7955, 6560, 6197, 5364⟩,
  ⟨2, 6384, 6582, 5741, 5523, 6044, 3584, 5503, 7502, 7489, 8055, 7005, 0, 6070, 6677, 5644, 5271, 1209, 3563, 5580, 7530, 6883, 7899, 6895, 3233⟩,
  ⟨2, 5768, 6642, 6226, 5975, 7341, 3625, 6121, 6430, 7988, 7874, 7175, 0, 6036, 6735, 6243, 5655, 1468, 2976, 5898, 6592, 7503, 7341, 6715, 0⟩,
  ⟨1, 6786, 7398, 6377, 6033, 6350, 0, 5425, 3894, 6987, 7451, 6324, 6924, 6977, 7626, 6551, 5886, 7648, 1510, 5378, 2671, 7634, 7660, 6733, 7091⟩,
  ⟨2, 6971, 7189, 6825, 6188, 6382, 0, 5924, 5558, 7975, 8039, 6210, 6095, 6778, 6989, 6620, 6026, 2109, 2323, 5663, 6120, 6893, 8028, 6363, 5418⟩,
  ⟨2, 7449, 7980, 6766, 5735, 7654, 1886, 4766, 2124, 6746, 5523, 4607, 7128, 6834, 6993, 6506, 5758, 7309, 2628, 5400, 5400, 6402, 7043, 6160, 6056⟩,
  ⟨1, 6529, 7094, 5785, 6518, 0, 3909, 5340, 5325, 6413, 7394, 6516, 6135, 6083, 6759, 6145, 6348, 4803, 2870, 5480, 6528, 6555, 7598, 6602, 5444⟩,
  ⟨1, 6794, 7329, 6772, 6529, 6965, 3570, 5837, 6520, 7496, 8060, 6907, 6676, 7075, 7639, 7012, 6338, 7164, 4470, 5554, 6193, 7326, 8107, 7015, 6723⟩,
  ⟨2, 6652, 7009, 6326, 6697, 6090, 3407, 5920, 7153, 7741, 8093, 6883, 5882, 6282, 6897, 6345, 5708, 3897, 2879, 5832, 7202, 7479, 8145, 6522, 5384⟩,
  ⟨1, 6915, 7438, 6646, 6568, 6575, 3338, 6017, 6750, 7437, 8062, 6969, 5967, 7007, 7362, 6171, 6796, 3287, 3747, 5923, 6753, 6861, 7978, 6725, 5370⟩,
  ⟨0, 6375, 6770, 6011, 5858, 6351, 3419, 5758, 7368, 7264, 7933, 7118, 4337, 5909, 6679, 5746, 6107, 2108, 3506, 5750, 7513, 6790, 7860, 6794, 3888⟩,
  ⟨2, 6688, 7419, 6778, 5994, 7209, 3212, 5418, 6736, 6405, 7926, 6145, 6927, 6692, 7363, 6509, 6013, 7308, 2805, 5349, 2782, 6364, 7658, 6544, 6715⟩,
  ⟨2, 6901, 6678, 6913, 6078, 6359, 2004, 6018, 5596, 7829, 7943, 6946, 5929, 6613, 7048, 6619, 6321, 5398, 2721, 5570, 6297, 6844, 7756, 6872, 5760⟩,
  ⟨2, 6290, 7118, 6024, 5965, 0, 2926, 5603, 7438, 6641, 7516, 6758, 4876, 6362, 7106, 6112, 5838, 1638, 3591, 5829, 7456, 7227, 7765, 6710, 3707⟩,
  ⟨2, 5926, 6808, 5705, 5348, 0, 4715, 6026, 7191, 6654, 7828, 7097, 6236, 5663, 6480, 5775, 5336, 4282, 4329, 5555, 7439, 6664, 7802, 6676, 5114⟩,
  ⟨1, 7753, 8333, 7684, 6531, 8751, 2241, 5084, 5069, 8221, 5742, 6762, 8067, 6993, 7546, 6886, 6220, 7116, 2564, 5334, 4203, 7970, 7265, 6913, 6905⟩,
  ⟨2, 6527, 7053, 6213, 6381, 0, 4300, 5546, 7454, 7580, 7926, 6940, 5571, 6443, 7021, 6223, 6098, 2701, 4432, 5802, 7521, 7457, 7971, 6913, 5696⟩,
  ⟨2, 6252, 6859, 6342, 6711, 7882, 3277, 5463, 6783, 6827, 7851, 6530, 3765, 6433, 6833, 6157, 6270, 1576, 2901, 5471, 6146, 6845, 7977, 6484, 2904⟩,
  ⟨2, 6775, 7522, 6727, 5652, 7822, 1792, 4524, 0, 8154, 7755, 4657, 5014, 6702, 6952, 6389, 5739, 6842, 1601, 5422, 3148, 8065, 6577, 6169, 5198⟩,
  ⟨0, 6671, 7504, 6444, 5784, 0, 1748, 5248, 7139, 6485, 7852, 6815, 5844, 6330, 6806, 6119, 5625, 2716, 4145, 5799, 6989, 6851, 7966, 6738, 4321⟩,
  ⟨0, 6702, 7710, 5864, 5557, 0, 3621, 5021, 5606, 7320, 8160, 6770, 5406, 6373, 7174, 6261, 5509, 1811, 3225, 5124, 5146, 7414, 8172, 6573, 5522⟩,
  ⟨0, 5858, 6303, 5876, 5561, 0, 4738, 6030, 7510, 6572, 7901, 6706, 5191, 5984, 6399, 5691, 5090, 1327, 4741, 5957, 7775, 6760, 8020, 6718, 4825⟩,
  ⟨0, 4799, 5750, 5550, 4174, 0, 3965, 6356, 7573, 6325, 6862, 7005, 0, 5532, 6383, 5248, 4418, 0, 4570, 6176, 7559, 6469, 7392, 6852, 2420⟩,
  ⟨0, 6081, 6592, 5973, 5586, 0, 4596, 5969, 7438, 6924, 7275, 6964, 5178, 5920, 6511, 5533, 5520, 0, 4714, 5895, 7403, 7086, 7598, 6784, 4975⟩,
  ⟨0, 5601, 6857, 6020, 5115, 0, 3863, 5288, 7591, 6426, 7934, 5592, 4570, 5627, 6418, 5742, 3445, 0, 3459, 5365, 7496, 6319, 7842, 5455, 1142⟩,
  ⟨0, 5798, 6355, 4617, 4665, 0, 4520, 5879, 7653, 6828, 7946, 6784, 0, 5815, 6467, 4814, 4563, 1004, 4605, 6019, 7429, 6922, 8066, 6873, 3579⟩,
  ⟨1, 5931, 6548, 5011, 4800, 0, 4202, 5642, 7005, 6727, 7602, 6701, 5901, 6025, 6774, 5598, 5198, 1338, 3675, 5623, 7095, 6872, 7724, 6853, 5868⟩,
  ⟨2, 6168, 6820, 6541, 6386, 6042, 2090, 5030, 6744, 6663, 7657, 6252, 5104, 5947, 6495, 6022, 4903, 3187, 2508, 4981, 6588, 6702, 7833, 6376, 3656⟩,
  ⟨1, 6454, 7377, 6415, 6053, 7809, 2869, 5070, 3672, 7936, 5798, 6753, 6822, 6215, 7128, 6109, 5663, 6065, 2630, 5334, 3619, 7362, 7084, 6775, 6342⟩,
  ⟨1, 6185, 6959, 5503, 5127, 0, 4042, 5484, 5445, 6944, 7974, 6802, 5538, 6057, 6752, 5386, 5011, 2678, 2711, 5540, 4799, 7199, 7852, 6881, 5262⟩,
  ⟨0, 6519, 7306, 6744, 5350, 6754, 4608, 6203, 7311, 6569, 7743, 6499, 7097, 5922, 6633, 6058, 5520, 2552, 4417, 5946, 7296, 6515, 7709, 6708, 4736⟩,
  ⟨0, 6238, 6963, 5587, 6636, 6858, 4979, 6047, 7941, 6668, 7911, 6774, 5511, 5982, 6659, 5704, 4863, 2260, 5166, 5970, 7783, 6789, 7973, 6768, 4990⟩,
  ⟨0, 6558, 6978, 5716, 5788, 0, 3259, 5726, 5741, 6894, 8031, 6507, 0, 6648, 6924, 5344, 5057, 6173, 2914, 5614, 5377, 7280, 8102, 6532, 3952⟩,
  ⟨0, 5767, 6626, 5695, 5881, 0, 3380, 5713, 7402, 6418, 7876, 6762, 3482, 5690, 6643, 5654, 5161, 0, 3135, 5885, 7159, 6590, 7888, 6743, 3270⟩,
  ⟨1, 6952, 7132, 5942, 5585, 7383, 0, 5139, 3609, 7852, 5697, 6271, 6343, 6901, 6675, 5840, 5430, 2780, 1463, 4908, 4769, 7160, 7113, 6101, 5414⟩,
  ⟨0, 6107, 6992, 6342, 5373, 0, 3332, 6062, 7045, 6235, 7763, 7055, 5471, 5744, 6631, 5858, 4480, 0, 4648, 6081, 7424, 6563, 7701, 6928, 4724⟩,
  ⟨2, 6699, 6815, 6666, 6246, 6795, 3449, 5991, 7317, 7156, 7929, 7253, 5315, 6480, 6781, 6012, 6017, 3722, 3580, 5902, 7170, 7047, 7998, 6953, 5590⟩,
  ⟨0, 5708, 6941, 4651, 5424, 0, 2505, 5267, 7514, 7847, 8071, 6827, 4985, 5936, 6898, 5558, 5513, 1553, 2545, 5705, 6722, 7289, 8013, 6698, 4589⟩,
  ⟨1, 5690, 6705, 5179, 5296, 0, 4169, 5917, 7249, 6265, 7118, 6375, 5115, 5755, 6626, 5567, 5212, 0, 4106, 5337, 6881, 6291, 7438, 6242, 5555⟩,
  ⟨2, 6914, 7562, 6593, 6389, 6612, 3119, 6451, 7116, 7117, 8181, 7307, 6226, 6331, 7022, 6102, 6118, 2146, 1671, 5483, 7084, 6675, 7765, 6912, 3392⟩,
  ⟨2, 6912, 7260, 6380, 6634, 6321, 2953, 6045, 6893, 6446, 7719, 6875, 6541, 6505, 7201, 5990, 6112, 4528, 1389, 5760, 5227, 7135, 7171, 6732, 5507⟩,
  ⟨2, 6604, 7260, 6652, 6885, 6605, 3355, 5420, 7242, 5815, 6646, 6813, 6660, 6709, 7414, 6339, 5853, 5802, 2521, 5390, 5649, 7174, 7054, 6540, 6108⟩,
  ⟨1, 7296, 7696, 6365, 5989, 8045, 1623, 5589, 4410, 7993, 7550, 7253, 7492, 7207, 7458, 6282, 6111, 7292, 1544, 5726, 5290, 7397, 7958, 7050, 7116⟩,
  ⟨1, 6773, 7531, 6997, 6338, 7067, 2447, 5615, 0, 7813, 5534, 6401, 7042, 6505, 7381, 6658, 5866, 5486, 3014, 5596, 1684, 7933, 6385, 6421, 6568⟩,
  ⟨0, 7562, 7913, 5807, 4584, 0, 4794, 6296, 7826, 6552, 8116, 6756, 4870, 6636, 6951, 5611, 4737, 0, 4780, 6186, 7638, 6787, 8064, 6666, 5532⟩,
  ⟨2, 6917, 6986, 5666, 5343, 0, 4356, 5348, 5726, 6936, 8094, 6394, 5128, 6676, 7101, 5925, 5368, 0, 3594, 5069, 4670, 6926, 7937, 6132, 3633⟩,
  ⟨0, 6034, 6568, 6021, 5947, 0, 4480, 5923, 7732, 6710, 8131, 6552, 4778, 5839, 6505, 5874, 5792, 0, 4536, 5780, 7692, 6664, 8013, 6624, 4945⟩,
  ⟨0, 6503, 6705, 6558, 6202, 8274, 3958, 5878, 2952, 7117, 7754, 6386, 6035, 6291, 6636, 6041, 5464, 3289, 2193, 5798, 4385, 6789, 7547, 6486, 5076⟩,
  ⟨2, 7160, 7852, 7085, 6178, 7904, 2515, 5109, 2375, 8090, 6191, 6233, 7133, 7166, 7504, 7094, 6131, 7427, 2456, 5643, 3455, 7974, 6314, 6273, 6808⟩,
  ⟨1, 6146, 6284, 6008, 5196, 8594, 1362, 5100, 5851, 6338, 7638, 6052, 5147, 5900, 6166, 6169, 5330, 4297, 2079, 5247, 6070, 6354, 7729, 6233, 4665⟩,
  ⟨2, 7282, 8025, 7047, 6138, 9110, 0, 3182, 3878, 7234, 5591, 4267, 6282, 6950, 7666, 6189, 5593, 8283, 217, 4184, 3443, 8093, 6201, 4433, 5612⟩,
  ⟨2, 6022, 6315, 7056, 6901, 0, 2825, 4314, 5487, 6459, 7884, 6476, 5251, 6054, 6591, 5990, 5459, 1576, 2198, 5418, 6264, 6689, 8027, 6530, 5271⟩,
  ⟨1, 6719, 7161, 5917, 5831, 0, 2922, 5495, 6294, 7898, 7616, 6721, 5292, 6676, 6997, 5759, 5606, 1537, 2849, 5492, 6909, 7195, 7888, 6721, 5275⟩,
  ⟨2, 6385, 6740, 5969, 6110, 0, 4489, 5522, 7753, 6587, 8202, 6671, 6238, 6359, 6827, 5663, 6299, 3335, 4540, 5683, 7811, 6464, 8080, 6582, 6324⟩,
  ⟨1, 6805, 7259, 5360, 5693, 7428, 3002, 5414, 5965, 7025, 7624, 6716, 6423, 6626, 7022, 5865, 5685, 4505, 2960, 5340, 5102, 6877, 7595, 6672, 5824⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : SubjectMetabolome -> Bool) (f : SubjectMetabolome -> Int) : List Int :=
  (subjects.filter pred).map f

def isCD  (s : SubjectMetabolome) : Bool := s.grp == 2
def isNI  (s : SubjectMetabolome) : Bool := s.grp == 0
def isIBD (s : SubjectMetabolome) : Bool := s.grp == 2 || s.grp == 1

/-- Equal-weight RKR-MBX7 multi-pathway stool metabolite index (zero fitted weights) -/
def rkrMbx7Base (s : SubjectMetabolome) : Int :=
  s.b_adr + s.b_ara + s.b_ce + s.b_cer + s.b_carn - s.b_cap - s.b_nic

def rkrMbx7Mean (s : SubjectMetabolome) : Int :=
  s.m_adr + s.m_ara + s.m_ce + s.m_cer + s.m_carn - s.m_cap - s.m_nic

theorem cohort_counts :
    subjects.length = 106 ∧
    (subjects.filter isCD).length = 50 ∧
    (subjects.filter isIBD).length = 80 ∧
    (subjects.filter isNI).length = 26 := by
  decide

theorem base_cd_sweep :
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) = 2218 ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_adr)) (scoresWhere isNI (fun s => s.b_adr)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_ce)) (scoresWhere isNI (fun s => s.b_ce)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_ara)) (scoresWhere isNI (fun s => s.b_ara)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_cer)) (scoresWhere isNI (fun s => s.b_cer)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_lpc)) (scoresWhere isNI (fun s => s.b_lpc)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_carn)) (scoresWhere isNI (fun s => s.b_carn)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => -s.b_uro)) (scoresWhere isNI (fun s => -s.b_uro)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => -s.b_cap)) (scoresWhere isNI (fun s => -s.b_cap)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => s.b_chol)) (scoresWhere isNI (fun s => s.b_chol)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => -s.b_nic)) (scoresWhere isNI (fun s => -s.b_nic)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => -s.b_deox)) (scoresWhere isNI (fun s => -s.b_deox)) ∧
    mw2 (scoresWhere isCD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isCD (fun s => -s.b_but)) (scoresWhere isNI (fun s => -s.b_but)) := by
  decide

theorem base_ibd_sweep :
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) = 3464 ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_adr)) (scoresWhere isNI (fun s => s.b_adr)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_ce)) (scoresWhere isNI (fun s => s.b_ce)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_ara)) (scoresWhere isNI (fun s => s.b_ara)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_cer)) (scoresWhere isNI (fun s => s.b_cer)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_lpc)) (scoresWhere isNI (fun s => s.b_lpc)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_carn)) (scoresWhere isNI (fun s => s.b_carn)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => -s.b_uro)) (scoresWhere isNI (fun s => -s.b_uro)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => -s.b_cap)) (scoresWhere isNI (fun s => -s.b_cap)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => s.b_chol)) (scoresWhere isNI (fun s => s.b_chol)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => -s.b_nic)) (scoresWhere isNI (fun s => -s.b_nic)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => -s.b_deox)) (scoresWhere isNI (fun s => -s.b_deox)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Base) (scoresWhere isNI rkrMbx7Base) > mw2 (scoresWhere isIBD (fun s => -s.b_but)) (scoresWhere isNI (fun s => -s.b_but)) := by
  decide

theorem mean_cd_sweep :
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) = 2223 ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_adr)) (scoresWhere isNI (fun s => s.m_adr)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_ce)) (scoresWhere isNI (fun s => s.m_ce)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_ara)) (scoresWhere isNI (fun s => s.m_ara)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_cer)) (scoresWhere isNI (fun s => s.m_cer)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_lpc)) (scoresWhere isNI (fun s => s.m_lpc)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_carn)) (scoresWhere isNI (fun s => s.m_carn)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => -s.m_uro)) (scoresWhere isNI (fun s => -s.m_uro)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => -s.m_cap)) (scoresWhere isNI (fun s => -s.m_cap)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => s.m_chol)) (scoresWhere isNI (fun s => s.m_chol)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => -s.m_nic)) (scoresWhere isNI (fun s => -s.m_nic)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => -s.m_deox)) (scoresWhere isNI (fun s => -s.m_deox)) ∧
    mw2 (scoresWhere isCD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isCD (fun s => -s.m_but)) (scoresWhere isNI (fun s => -s.m_but)) := by
  decide

theorem mean_ibd_sweep :
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) = 3567 ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_adr)) (scoresWhere isNI (fun s => s.m_adr)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_ce)) (scoresWhere isNI (fun s => s.m_ce)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_ara)) (scoresWhere isNI (fun s => s.m_ara)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_cer)) (scoresWhere isNI (fun s => s.m_cer)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_lpc)) (scoresWhere isNI (fun s => s.m_lpc)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_carn)) (scoresWhere isNI (fun s => s.m_carn)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_uro)) (scoresWhere isNI (fun s => -s.m_uro)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_cap)) (scoresWhere isNI (fun s => -s.m_cap)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => s.m_chol)) (scoresWhere isNI (fun s => s.m_chol)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_nic)) (scoresWhere isNI (fun s => -s.m_nic)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_deox)) (scoresWhere isNI (fun s => -s.m_deox)) ∧
    mw2 (scoresWhere isIBD rkrMbx7Mean) (scoresWhere isNI rkrMbx7Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_but)) (scoresWhere isNI (fun s => -s.m_but)) := by
  decide


end RKRCrohnsMetabolomics

-- ============================================================================
-- MODULE 09_MultiOmic_Stool_Fusion
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Non-Invasive Multi-Omic Stool Fusion vs Clinical Fecal Calprotectin in Crohn's Disease & IBD
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 83 matched subjects across all 4 stool modalities)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsMultiOmicFusion

/--
  One unique human subject from HMP2/IBDMDB with all four non-invasive stool assays:
  grp: 2 = Crohn's Disease (36), 1 = Ulcerative Colitis (24), 0 = non-IBD control (23).
  b_* = baseline visit; m_* = longitudinal subject mean.
  mbx  = frozen RKR-MBX7 LC-MS metabolomics score
  prot = frozen RKR-PROT9 stool metaproteomics score
  mgx  = frozen RKR-MB8b gut microbiome DNA score
  fcal = clinical Fecal Calprotectin round(1000 * log10(1 + ug/g))
-/
structure SubjectMultiOmic where
  grp    : Nat
  b_mbx  : Int
  b_prot : Int
  b_mgx  : Int
  b_fcal : Int
  m_mbx  : Int
  m_prot : Int
  m_mgx  : Int
  m_fcal : Int

def subjects : List SubjectMultiOmic := [
  ⟨2, 17038, 135, -1, 2290, 16263, 851, 5, 1863⟩,
  ⟨2, 27153, 2100, 10, 2256, 22152, 2479, 4, 1632⟩,
  ⟨1, 22951, -1225, -39, 1171, 21435, -1434, -49, 1177⟩,
  ⟨1, 16754, 2886, -9, 1023, 20007, 1228, -39, 1227⟩,
  ⟨1, 16109, 1021, -96, 2377, 19170, 1588, -24, 2297⟩,
  ⟨1, 23769, 58, -38, 714, 22125, -494, -61, 1294⟩,
  ⟨2, 25313, 1635, 8, 2183, 20088, 1555, -6, 1850⟩,
  ⟨2, 24896, 1748, 117, 2061, 27301, 1666, 180, 1434⟩,
  ⟨2, 19684, 778, -72, 1934, 17119, -989, -73, 1405⟩,
  ⟨1, 22995, -1099, -4, 1253, 20783, -2590, -7, 1756⟩,
  ⟨2, 17491, 688, -108, 1345, 16327, -543, -102, 1267⟩,
  ⟨1, 23153, -1681, -62, 2289, 23630, -1187, -41, 2143⟩,
  ⟨1, 18558, 699, -4, 1505, 16604, -277, -5, 1173⟩,
  ⟨2, 21620, -2163, -51, 2268, 26088, -522, -44, 2440⟩,
  ⟨2, 24480, 1584, -61, 1179, 23483, -291, -39, 1134⟩,
  ⟨0, 13243, -346, -43, 1221, 15169, -1078, -65, 1254⟩,
  ⟨2, 17155, -394, -32, 1310, 19752, 424, -17, 1318⟩,
  ⟨2, 17131, -1623, -71, 1943, 20709, -213, -25, 1501⟩,
  ⟨1, 24758, 1079, -41, 2096, 18130, -490, -138, 1577⟩,
  ⟨2, 30029, 1748, 167, 1738, 30818, 2642, 72, 2104⟩,
  ⟨1, 13976, -1582, -48, 2536, 12731, -2024, -45, 1640⟩,
  ⟨1, 25963, 2438, 3, 1329, 23483, 1970, -13, 1371⟩,
  ⟨1, 28507, 301, 0, 2415, 23471, 102, -73, 2182⟩,
  ⟨2, 25967, 537, -55, 1653, 18905, -1106, -60, 1338⟩,
  ⟨2, 15933, 352, 4, 2355, 19971, -916, -19, 1747⟩,
  ⟨2, 26011, 3209, -2, 2401, 25509, 1175, -20, 2398⟩,
  ⟨2, 26183, 1185, 15, 2380, 21044, 1563, 123, 1963⟩,
  ⟨2, 31373, 2225, -7, 2371, 24526, 126, -19, 2256⟩,
  ⟨2, 26837, 2234, -52, 2306, 21232, 83, -44, 2366⟩,
  ⟨0, 13925, -263, -33, 2167, 12492, -1028, -8, 1968⟩,
  ⟨0, 16869, -1924, -32, 2056, 19687, -1237, -28, 1349⟩,
  ⟨1, 24641, 699, -15, 2371, 25446, 99, -16, 1941⟩,
  ⟨0, 14400, -551, -97, 2308, 13846, -1056, -31, 1255⟩,
  ⟨2, 21666, 275, -60, 2277, 23880, -748, -24, 2331⟩,
  ⟨2, 26116, 1097, -3, 2479, 28508, 226, -6, 2461⟩,
  ⟨0, 16447, -263, -21, 1185, 20256, -335, -18, 1383⟩,
  ⟨0, 27575, 0, 2, 1517, 23259, 329, -5, 1411⟩,
  ⟨1, 26809, -1760, 19, 1919, 25282, -1149, -54, 2238⟩,
  ⟨0, 15431, 445, -63, 1627, 15633, -715, -91, 1445⟩,
  ⟨0, 16976, -406, -18, 1576, 18563, -988, -31, 1734⟩,
  ⟨0, 12975, -1213, -55, 2128, 14066, -346, -79, 1664⟩,
  ⟨1, 17430, -1903, -7, 2454, 20555, 891, -9, 1865⟩,
  ⟨2, 25644, -1002, -18, 2545, 20463, -28, -27, 2569⟩,
  ⟨2, 21187, -176, -15, 2438, 15728, -1919, -55, 1349⟩,
  ⟨2, 22206, -2808, -24, 1412, 17263, -1043, -19, 1302⟩,
  ⟨1, 27519, -125, -57, 2441, 27800, 1131, -97, 2519⟩,
  ⟨1, 24982, 497, -37, 2505, 25204, 1290, 39, 2554⟩,
  ⟨1, 24787, -110, -17, 2525, 20953, -958, -33, 2549⟩,
  ⟨0, 22188, 564, -2, 1369, 17293, -527, -38, 1251⟩,
  ⟨2, 25458, -1577, -55, 2505, 25731, -99, -30, 2367⟩,
  ⟨2, 24907, 176, -3, 2346, 23708, 739, -32, 2312⟩,
  ⟨2, 16868, 87, -43, 2008, 17636, -1290, -47, 1639⟩,
  ⟨2, 13046, -1552, -60, 2394, 17652, -1140, -56, 1862⟩,
  ⟨1, 31727, 1301, -7, 2352, 26863, -362, 3, 2095⟩,
  ⟨2, 16328, -1479, -8, 2292, 18252, -1020, -16, 1419⟩,
  ⟨2, 25306, 97, -69, 2187, 18897, -133, -57, 2065⟩,
  ⟨2, 28182, 3592, 44, 1908, 25601, 1811, 84, 1292⟩,
  ⟨0, 19407, -1829, -81, 2312, 17652, -2386, -45, 1391⟩,
  ⟨0, 17191, 1066, -23, 2251, 18779, 1384, -23, 1581⟩,
  ⟨0, 12830, -2045, -46, 1124, 13793, -2905, -50, 1168⟩,
  ⟨0, 9952, -5029, -84, 1243, 10835, -3956, -91, 1263⟩,
  ⟨0, 14442, -1600, -85, 1436, 12408, -1810, -81, 1576⟩,
  ⟨0, 11036, -3123, -62, 1494, 12039, -1705, -60, 1313⟩,
  ⟨1, 12446, -2404, -73, 2492, 15635, -1227, 47, 2471⟩,
  ⟨2, 24837, 699, -4, 2455, 19065, 504, -19, 1736⟩,
  ⟨1, 26169, 2748, 156, 2450, 23216, 537, 16, 2090⟩,
  ⟨0, 21862, -1314, -80, 1452, 16322, -41, -81, 1639⟩,
  ⟨0, 21256, -1301, -85, 1197, 14332, -703, -108, 1232⟩,
  ⟨0, 14876, -3266, -54, 1142, 14128, -1549, -102, 1179⟩,
  ⟨0, 15420, -4294, -27, 1172, 11984, -2349, -52, 1198⟩,
  ⟨2, 23781, 643, -34, 2090, 19530, -366, -86, 2352⟩,
  ⟨1, 12784, -3674, -45, 1340, 13717, -3674, -46, 1496⟩,
  ⟨2, 24500, 1280, -10, 2544, 20565, -921, -42, 2306⟩,
  ⟨2, 24509, 1079, -20, 2444, 23187, 657, -22, 1800⟩,
  ⟨2, 25231, -865, -33, 2345, 24206, -554, -59, 2261⟩,
  ⟨1, 28179, 374, -69, 2341, 27080, -614, -48, 2137⟩,
  ⟨1, 26644, -539, -16, 1841, 23286, -942, 36, 1614⟩,
  ⟨0, 14776, -2946, -25, 1177, 12969, -3253, -52, 1189⟩,
  ⟨2, 15208, -1752, -49, 2386, 16407, 491, -47, 2195⟩,
  ⟨0, 14167, -3806, -73, 1161, 13694, -2894, -45, 1183⟩,
  ⟨0, 24406, -21, 97, 1908, 19730, -669, 18, 1298⟩,
  ⟨2, 28555, 3076, 113, 2121, 27223, 2307, 164, 2409⟩,
  ⟨1, 17211, 845, 0, 1536, 18234, -313, -36, 1531⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

/-- Exact integer 2 * rank within the cohort (parameter-free equal-scale normalization). -/
def rank2Of (v : Int) (all : List Int) : Int :=
  all.foldl (fun acc u => if v > u then acc + 2 else if v == u then acc + 1 else acc) 0

def ranks2 (vals : List Int) : List Int :=
  vals.map (fun v => rank2Of v vals)

def zipAdd2 (a b : List Int) : List Int :=
  (a.zip b).map (fun (x, y) => x + y)

def zipAdd3 (a b c : List Int) : List Int :=
  ((a.zip b).zip c).map (fun ((x, y), z) => x + y + z)

def isCD  (s : SubjectMultiOmic) : Bool := s.grp == 2
def isNI  (s : SubjectMultiOmic) : Bool := s.grp == 0
def isIBD (s : SubjectMultiOmic) : Bool := s.grp == 2 || s.grp == 1

def filterScores (pred : SubjectMultiOmic -> Bool) (scores : List Int) : List Int :=
  ((subjects.zip scores).filter (fun (s, _) => pred s)).map (fun (_, v) => v)

def bMbx  : List Int := subjects.map (fun s => s.b_mbx)
def bProt : List Int := subjects.map (fun s => s.b_prot)
def bMgx  : List Int := subjects.map (fun s => s.b_mgx)
def bFcal : List Int := subjects.map (fun s => s.b_fcal)

def mMbx  : List Int := subjects.map (fun s => s.m_mbx)
def mProt : List Int := subjects.map (fun s => s.m_prot)
def mMgx  : List Int := subjects.map (fun s => s.m_mgx)
def mFcal : List Int := subjects.map (fun s => s.m_fcal)

/-- Equal-weight rank-sum fusions computed directly inside Lean 4 (zero fitted weights) -/
def fus2Base : List Int := zipAdd2 (ranks2 bMbx) (ranks2 bFcal)
def fus2Mean : List Int := zipAdd2 (ranks2 mMbx) (ranks2 mFcal)
def fus3Base : List Int := zipAdd3 (ranks2 bMbx) (ranks2 bProt) (ranks2 bFcal)
def fus3Mean : List Int := zipAdd3 (ranks2 mMbx) (ranks2 mProt) (ranks2 mFcal)

def aucCD  (scores : List Int) : Nat := mw2 (filterScores isCD scores)  (filterScores isNI scores)
def aucIBD (scores : List Int) : Nat := mw2 (filterScores isIBD scores) (filterScores isNI scores)

theorem cohort_counts :
    subjects.length = 83 ∧
    (subjects.filter isCD).length = 36 ∧
    (subjects.filter isIBD).length = 60 ∧
    (subjects.filter isNI).length = 23 := by
  decide

/-- RKR-FUSION-2X (LC-MS Metabolomics + Clinical Fecal Calprotectin) beats every single modality on all 4 tasks -/
theorem fusion2_strict_sweep :
    aucCD fus2Base = 1501 ∧
    aucIBD fus2Base = 2423 ∧
    aucCD fus2Mean = 1498 ∧
    aucIBD fus2Mean = 2475 ∧
    aucCD fus2Base > aucCD bMbx ∧ aucCD fus2Base > aucCD bFcal ∧ aucCD fus2Base > aucCD bProt ∧ aucCD fus2Base > aucCD bMgx ∧
    aucIBD fus2Base > aucIBD bMbx ∧ aucIBD fus2Base > aucIBD bFcal ∧ aucIBD fus2Base > aucIBD bProt ∧ aucIBD fus2Base > aucIBD bMgx ∧
    aucCD fus2Mean > aucCD mMbx ∧ aucCD fus2Mean > aucCD mFcal ∧ aucCD fus2Mean > aucCD mProt ∧ aucCD fus2Mean > aucCD mMgx ∧
    aucIBD fus2Mean > aucIBD mMbx ∧ aucIBD fus2Mean > aucIBD mFcal ∧ aucIBD fus2Mean > aucIBD mProt ∧ aucIBD fus2Mean > aucIBD mMgx := by
  decide

/-- RKR-FUSION-3X (LC-MS Metabolomics + Stool Proteomics + Clinical Fecal Calprotectin) beats every single modality on all 4 tasks -/
theorem fusion3_strict_sweep :
    aucCD fus3Base = 1501 ∧
    aucIBD fus3Base = 2446 ∧
    aucCD fus3Mean = 1470 ∧
    aucIBD fus3Mean = 2418 ∧
    aucCD fus3Base > aucCD bMbx ∧ aucCD fus3Base > aucCD bFcal ∧ aucCD fus3Base > aucCD bProt ∧ aucCD fus3Base > aucCD bMgx ∧
    aucIBD fus3Base > aucIBD bMbx ∧ aucIBD fus3Base > aucIBD bFcal ∧ aucIBD fus3Base > aucIBD bProt ∧ aucIBD fus3Base > aucIBD bMgx ∧
    aucCD fus3Mean > aucCD mMbx ∧ aucCD fus3Mean > aucCD mFcal ∧ aucCD fus3Mean > aucCD mProt ∧ aucCD fus3Mean > aucCD mMgx ∧
    aucIBD fus3Mean > aucIBD mMbx ∧ aucIBD fus3Mean > aucIBD mFcal ∧ aucIBD fus3Mean > aucIBD mProt ∧ aucIBD fus3Mean > aucIBD mMgx := by
  decide


end RKRCrohnsMultiOmicFusion

-- ============================================================================
-- MODULE 10_ZeroShot_Vedolizumab
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Zero-Shot Cross-Drug Biologic Non-Response Prediction (Vedolizumab anti-a4b7 + Infliximab anti-TNF)
  Dataset: GSE73661 (Arijs et al., Gut 2018; 50 baseline W0 human IBD patients prior to biologic therapy)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsVedolizumabZeroShot

/--
  One baseline (Week 0, pre-treatment) human IBD patient from GSE73661 (GPL6244).
  drug: 1 = Vedolizumab (anti-a4b7 integrin), 2 = Infliximab (anti-TNF).
  nr  : 1 = Induction Non-Responder (Mayo endoscopic subscore 2-3), 0 = Responder (Mayo 0-1).
  Gene values are round(1000 * log2_expression).
-/
structure PatientW0 where
  drug      : Nat
  nr        : Nat
  g0s2      : Int
  il13ra2   : Int
  mmp1      : Int
  s100a8    : Int
  stc1      : Int
  tnfrsf11b : Int
  ptgs2     : Int
  il11      : Int
  osm       : Int
  trem1     : Int
  piwil1    : Int
  maats1    : Int
  rgs13     : Int
  dchs2     : Int

def patients : List PatientW0 := [
  ⟨2, 1, 10600, 7305, 11441, 11234, 8545, 7873, 10770, 8399, 9698, 9316, 5290, 3982, 5005, 4727⟩,
  ⟨2, 1, 8708, 7450, 9702, 8140, 7450, 7642, 7677, 7313, 6748, 6915, 4953, 3938, 5993, 4493⟩,
  ⟨2, 1, 9600, 6915, 11405, 9342, 8177, 7834, 10036, 8672, 7687, 7745, 4694, 3943, 7348, 4537⟩,
  ⟨2, 1, 9540, 7388, 11371, 9560, 9252, 8929, 10270, 8166, 7803, 8175, 5095, 3976, 5104, 4352⟩,
  ⟨2, 1, 9825, 6934, 10380, 10018, 7530, 8266, 9731, 7532, 8444, 8081, 5073, 4034, 4698, 4590⟩,
  ⟨1, 1, 7459, 4350, 6016, 4853, 5459, 6435, 5833, 6908, 6078, 5350, 5514, 4294, 4517, 4799⟩,
  ⟨1, 1, 7965, 5423, 10501, 8055, 6633, 7281, 7281, 7031, 6196, 6590, 4932, 4055, 4473, 4757⟩,
  ⟨1, 1, 8284, 5152, 7523, 8091, 5815, 6355, 6895, 6624, 5945, 6025, 5105, 4259, 5728, 4606⟩,
  ⟨1, 0, 8913, 7522, 8769, 9309, 8401, 8821, 9464, 7676, 6804, 7392, 4924, 3839, 4932, 4648⟩,
  ⟨1, 1, 10917, 9290, 11205, 11040, 10173, 10383, 11077, 9054, 8740, 8948, 4958, 4501, 5990, 4600⟩,
  ⟨2, 1, 9527, 5933, 12098, 10506, 8525, 7345, 9694, 8075, 7712, 8334, 4813, 3836, 5038, 4559⟩,
  ⟨1, 1, 7734, 4975, 7316, 6636, 6276, 7083, 8049, 6747, 6201, 5914, 5477, 4305, 4815, 4699⟩,
  ⟨1, 1, 11419, 6720, 12076, 12187, 9286, 9195, 10958, 9840, 10494, 10329, 4930, 3920, 4830, 4944⟩,
  ⟨2, 1, 8540, 5612, 9618, 8227, 6698, 7130, 8799, 7203, 7183, 6752, 6460, 4866, 5042, 5054⟩,
  ⟨2, 1, 8568, 4646, 7700, 8971, 5976, 7094, 7161, 6485, 6613, 6535, 4701, 3908, 5241, 4364⟩,
  ⟨1, 0, 7329, 3877, 5490, 5196, 5069, 6255, 5864, 6867, 6097, 5427, 4945, 4228, 4628, 4628⟩,
  ⟨2, 1, 10977, 7941, 11785, 11222, 9469, 9315, 11562, 8893, 10301, 9904, 5044, 3758, 7545, 4603⟩,
  ⟨2, 0, 9927, 5606, 11110, 10101, 7166, 7606, 9151, 7005, 8729, 8808, 4462, 4044, 5697, 4382⟩,
  ⟨1, 0, 9031, 5243, 8582, 8212, 6508, 6122, 7661, 6777, 7392, 7230, 4962, 4346, 5045, 4734⟩,
  ⟨2, 1, 10338, 6731, 11923, 10419, 8376, 9454, 10895, 8591, 9486, 9201, 6272, 3833, 7049, 4392⟩,
  ⟨2, 0, 7878, 4708, 8870, 7244, 6228, 6345, 7260, 6842, 6662, 6081, 4998, 4111, 4612, 4643⟩,
  ⟨1, 1, 10802, 5736, 12663, 11536, 7317, 7408, 10468, 8094, 9474, 9646, 5072, 4243, 5303, 4397⟩,
  ⟨1, 1, 8573, 5550, 9892, 8735, 7164, 7026, 8177, 7048, 6289, 6624, 4923, 4151, 5128, 4491⟩,
  ⟨1, 1, 8349, 4988, 9863, 8446, 6458, 7016, 7463, 6895, 6444, 6320, 4969, 4331, 4525, 4540⟩,
  ⟨1, 1, 9688, 6738, 11284, 9388, 8297, 7797, 9602, 7251, 7276, 7485, 5127, 3951, 5754, 4419⟩,
  ⟨2, 1, 9278, 6659, 12391, 10010, 7783, 8411, 9759, 8153, 7724, 8362, 5026, 4011, 4842, 4710⟩,
  ⟨2, 1, 10490, 6576, 11731, 10154, 7566, 7899, 10379, 8257, 9764, 9000, 4783, 3949, 8033, 4463⟩,
  ⟨2, 0, 10281, 5249, 12030, 10626, 7596, 6864, 9885, 8298, 9193, 8798, 5081, 3995, 4820, 4467⟩,
  ⟨1, 1, 9481, 7267, 10108, 9030, 9063, 9246, 9805, 8052, 7386, 7106, 4843, 4040, 6761, 4502⟩,
  ⟨2, 1, 9037, 5682, 10142, 8463, 6978, 7432, 8776, 7315, 7669, 6865, 4696, 4040, 5550, 4615⟩,
  ⟨1, 0, 8158, 4619, 8288, 8299, 6411, 6177, 6824, 6761, 6451, 6173, 5063, 3987, 5333, 4916⟩,
  ⟨1, 1, 10484, 6623, 8240, 11149, 7255, 7413, 9739, 6865, 8973, 8530, 5601, 4749, 4423, 4649⟩,
  ⟨2, 1, 8029, 4718, 8276, 7593, 5899, 7064, 7051, 6566, 6349, 6253, 4314, 4485, 5097, 4400⟩,
  ⟨1, 1, 9435, 5339, 10954, 8965, 7605, 7802, 8718, 7488, 7277, 7468, 5145, 4194, 5259, 4579⟩,
  ⟨1, 1, 9733, 7173, 9910, 9343, 7596, 8036, 9979, 7929, 7792, 7762, 5026, 3980, 4762, 4667⟩,
  ⟨2, 0, 8482, 4936, 8454, 9514, 6261, 7033, 7927, 6880, 7136, 6775, 5025, 4575, 4824, 4888⟩,
  ⟨1, 1, 11607, 8533, 12062, 11868, 9839, 10257, 11692, 9916, 10563, 10394, 4755, 4045, 6830, 4343⟩,
  ⟨1, 1, 9410, 7391, 11307, 10001, 8001, 8689, 9607, 7675, 6973, 7467, 5498, 3986, 5181, 4779⟩,
  ⟨2, 0, 8171, 5503, 9129, 8280, 6893, 7283, 8569, 6840, 6759, 6724, 5764, 3799, 5576, 4356⟩,
  ⟨1, 0, 7591, 4346, 9235, 4922, 5718, 6831, 6365, 6907, 5894, 5491, 5267, 4119, 4450, 4846⟩,
  ⟨1, 1, 9061, 5124, 9372, 9193, 6694, 6963, 7308, 7160, 6326, 6549, 4766, 3960, 5908, 4890⟩,
  ⟨2, 0, 8500, 5179, 10107, 7966, 6622, 6981, 8425, 7473, 6975, 6813, 4764, 4149, 5680, 4732⟩,
  ⟨2, 0, 8781, 4128, 9372, 8613, 5776, 6650, 7219, 7052, 6864, 6908, 4977, 3931, 6074, 4808⟩,
  ⟨2, 1, 9221, 7330, 11461, 9963, 8822, 8283, 10243, 8306, 7827, 8074, 4819, 4185, 7320, 4431⟩,
  ⟨1, 1, 9680, 6173, 11933, 10739, 6785, 7557, 8551, 7823, 6912, 7776, 4906, 4266, 5353, 4772⟩,
  ⟨2, 0, 7859, 4439, 7724, 7073, 5865, 6924, 7336, 6871, 6251, 5845, 4986, 4108, 5434, 4873⟩,
  ⟨1, 0, 7892, 5192, 9150, 8022, 6006, 6685, 7038, 6440, 6119, 6475, 4948, 4321, 4929, 4504⟩,
  ⟨1, 1, 10407, 6781, 11459, 10620, 8415, 8482, 10457, 8243, 9306, 8613, 4746, 4126, 5090, 4502⟩,
  ⟨1, 1, 9569, 7836, 9526, 10298, 7430, 7796, 8049, 7159, 6303, 6368, 4765, 4046, 5042, 4489⟩,
  ⟨1, 1, 8191, 4506, 8910, 7729, 6079, 6374, 5848, 6704, 6274, 5899, 4949, 3968, 5066, 4776⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : PatientW0 -> Bool) (f : PatientW0 -> Int) : List Int :=
  (patients.filter pred).map f

def isVdzNR (p : PatientW0) : Bool := p.drug == 1 && p.nr == 1
def isVdzR  (p : PatientW0) : Bool := p.drug == 1 && p.nr == 0
def isAllNR (p : PatientW0) : Bool := p.nr == 1
def isAllR  (p : PatientW0) : Bool := p.nr == 0

/-- Frozen zero-shot RKR-CD5 score (identical to anti-TNF Proof #2, zero refitting) -/
def rkrCD5 (p : PatientW0) : Int := p.g0s2 + p.il13ra2 + p.mmp1 + p.s100a8 + p.stc1
def arijs09 (p : PatientW0) : Int := p.tnfrsf11b + p.stc1 + p.ptgs2 + p.il13ra2 + p.il11
def verstockt20 (p : PatientW0) : Int := p.piwil1 + p.maats1 + p.rgs13 + p.dchs2

theorem cohort_counts :
    patients.length = 50 ∧
    (patients.filter isVdzNR).length = 21 ∧
    (patients.filter isVdzR).length = 6 ∧
    (patients.filter isAllNR).length = 36 ∧
    (patients.filter isAllR).length = 14 := by
  decide

/-- Blind zero-shot Vedolizumab (anti-a4b7 integrin) Week-6 induction non-response (denom = 252) -/
theorem vedolizumab_zeroshot_sweep :
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) = 208 ∧
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) > mw2 (scoresWhere isVdzNR arijs09) (scoresWhere isVdzR arijs09) ∧
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) > mw2 (scoresWhere isVdzNR (fun p => p.s100a8)) (scoresWhere isVdzR (fun p => p.s100a8)) ∧
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) > mw2 (scoresWhere isVdzNR (fun p => p.trem1)) (scoresWhere isVdzR (fun p => p.trem1)) ∧
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) > mw2 (scoresWhere isVdzNR (fun p => p.osm)) (scoresWhere isVdzR (fun p => p.osm)) ∧
    mw2 (scoresWhere isVdzNR rkrCD5) (scoresWhere isVdzR rkrCD5) > mw2 (scoresWhere isVdzNR verstockt20) (scoresWhere isVdzR verstockt20) := by
  decide

/-- Combined cross-class biologic induction non-response (Vedolizumab + Infliximab, denom = 1008) -/
theorem all_biologics_induction_sweep :
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) = 806 ∧
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) > mw2 (scoresWhere isAllNR arijs09) (scoresWhere isAllR arijs09) ∧
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) > mw2 (scoresWhere isAllNR (fun p => p.s100a8)) (scoresWhere isAllR (fun p => p.s100a8)) ∧
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) > mw2 (scoresWhere isAllNR (fun p => p.trem1)) (scoresWhere isAllR (fun p => p.trem1)) ∧
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) > mw2 (scoresWhere isAllNR (fun p => p.osm)) (scoresWhere isAllR (fun p => p.osm)) ∧
    mw2 (scoresWhere isAllNR rkrCD5) (scoresWhere isAllR rkrCD5) > mw2 (scoresWhere isAllNR verstockt20) (scoresWhere isAllR verstockt20) := by
  decide


end RKRCrohnsVedolizumabZeroShot

-- ============================================================================
-- MODULE 11_ZeroShot_Phase3_UNITI2
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Blind Zero-Shot Validation of Frozen RKR-MUC6 on Phase 3 UNITI-2 Crohn's Disease (SES-CD Endoscopy)
  Dataset: GSE112366 (Janssen Phase 3 CNTO1275CRD3002 / VanDussen et al., Gastroenterology 2018; 388 ileal biopsies)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsUNITI2Phase3

/--
  One human ileal biopsy from Phase 3 UNITI-2 Crohn's Disease (388 biopsies, GPL13158).
  vis : 0 = Normal (26), 1 = Baseline Week-0 CD (141), 2 = Follow-up CD (221).
  ile : 1 = Ileal involvement, 0 = Colon only / Normal.
  ses : Ileum SES-CD endoscopic score (-1 if unrecorded).
  Genes are round(1000 * log2_expression).
-/
structure BiopsyRow where
  vis    : Nat
  ile    : Nat
  ses    : Int
  s100a8 : Int
  s100a9 : Int
  lcn2   : Int
  duox2  : Int
  trem1  : Int
  osm    : Int
  apoa1  : Int

def biopsies : List BiopsyRow := [
  ⟨1, 1, -1, 9114, 8358, 11222, 9642, 5044, 6131, 6093⟩,
  ⟨1, 0, 0, 5104, 5882, 6041, 4261, 3938, 4795, 11379⟩,
  ⟨1, 1, 8, 6300, 6499, 9311, 7775, 3719, 4654, 8204⟩,
  ⟨1, 1, 7, 9119, 7617, 10289, 10019, 5009, 4807, 11444⟩,
  ⟨1, 1, 4, 11396, 10196, 11664, 9649, 9072, 6242, 6027⟩,
  ⟨1, 1, -1, 5451, 5627, 7464, 6492, 3594, 4605, 10980⟩,
  ⟨1, 1, 3, 3973, 5695, 7937, 5640, 4043, 4600, 12705⟩,
  ⟨1, 1, 11, 10155, 8845, 10578, 10333, 5768, 4871, 5218⟩,
  ⟨1, 1, -1, 6953, 6368, 9872, 9307, 4430, 4775, 5222⟩,
  ⟨1, 0, 3, 5761, 5474, 9208, 8615, 4381, 4456, 12335⟩,
  ⟨1, 1, -1, 9649, 8448, 9534, 9248, 5013, 4299, 7773⟩,
  ⟨1, 1, 6, 4878, 5517, 10169, 8583, 4300, 4154, 7375⟩,
  ⟨1, 1, 5, 7779, 6603, 9884, 9380, 4500, 4127, 8341⟩,
  ⟨1, 0, 0, 4141, 5629, 7847, 4652, 3837, 4598, 12100⟩,
  ⟨1, 1, 0, 6848, 5771, 10103, 7625, 4470, 4237, 9134⟩,
  ⟨1, 1, 4, 10308, 8955, 10745, 10300, 7234, 4505, 5997⟩,
  ⟨1, 1, 0, 5250, 5918, 8799, 4503, 3932, 4223, 12377⟩,
  ⟨1, 1, 0, 9501, 8007, 11652, 10764, 5828, 4679, 5932⟩,
  ⟨1, 1, -1, 9753, 8211, 10780, 10600, 6136, 5074, 8443⟩,
  ⟨1, 1, -1, 4502, 5794, 7542, 5777, 3970, 4510, 12361⟩,
  ⟨1, 1, 0, 7016, 5960, 9283, 8164, 5094, 4470, 7511⟩,
  ⟨1, 0, 0, 5557, 5462, 7912, 3742, 3993, 4152, 11821⟩,
  ⟨1, 1, 4, 4955, 5291, 9089, 6749, 3787, 4533, 10544⟩,
  ⟨1, 1, -1, 4618, 5342, 7704, 5039, 4182, 4357, 12327⟩,
  ⟨1, 1, -1, 10193, 8985, 10840, 10714, 5505, 4983, 9366⟩,
  ⟨1, 1, 4, 9542, 7967, 10338, 10364, 5066, 4939, 9047⟩,
  ⟨1, 0, 6, 11565, 10961, 10302, 9886, 7020, 4797, 8617⟩,
  ⟨1, 1, 9, 9221, 8276, 10589, 9910, 5162, 4517, 8782⟩,
  ⟨1, 0, 0, 6317, 5490, 9095, 7319, 4016, 4623, 12310⟩,
  ⟨1, 0, 0, 5619, 5963, 11407, 9853, 3740, 4499, 11038⟩,
  ⟨1, 0, 3, 5032, 6319, 9717, 8587, 3908, 4484, 10929⟩,
  ⟨1, 1, 0, 5631, 5774, 10628, 8918, 3828, 4783, 8663⟩,
  ⟨1, 1, 4, 9696, 8782, 9685, 9418, 6231, 5577, 7457⟩,
  ⟨1, 1, 6, 8416, 7676, 11728, 10126, 4475, 4306, 8562⟩,
  ⟨1, 1, 4, 8006, 7042, 10562, 9807, 4068, 4481, 11002⟩,
  ⟨1, 1, 0, 5061, 5139, 8242, 4968, 4290, 4454, 11047⟩,
  ⟨1, 0, -1, 5004, 5877, 6054, 3243, 3718, 4570, 11798⟩,
  ⟨1, 0, 0, 4112, 5219, 7547, 4425, 3774, 4378, 11321⟩,
  ⟨1, 1, 0, 4065, 5756, 9480, 8141, 3881, 4582, 9334⟩,
  ⟨1, 1, -1, 6751, 7168, 10570, 7652, 4232, 5726, 6361⟩,
  ⟨1, 1, 5, 9555, 8036, 10398, 10329, 7154, 5905, 5846⟩,
  ⟨1, 1, 4, 8274, 7203, 9882, 8541, 5283, 4683, 10675⟩,
  ⟨1, 1, 3, 9572, 8522, 9911, 8402, 4646, 5339, 9341⟩,
  ⟨1, 1, 0, 6464, 6067, 9293, 8684, 4076, 4345, 10415⟩,
  ⟨1, 1, -1, 4576, 5157, 8971, 6740, 3715, 4332, 10873⟩,
  ⟨1, 0, 0, 4899, 5648, 6410, 4768, 4071, 4500, 11633⟩,
  ⟨1, 1, 5, 9854, 8484, 9484, 8542, 6233, 4573, 9660⟩,
  ⟨1, 1, 3, 6175, 5885, 9621, 8010, 3998, 4569, 10631⟩,
  ⟨1, 1, 12, 8945, 7597, 9888, 9496, 5622, 4664, 10626⟩,
  ⟨1, 1, 4, 8957, 7192, 10991, 9898, 5802, 4719, 10314⟩,
  ⟨1, 1, -1, 9463, 8118, 10469, 9635, 6272, 4993, 5035⟩,
  ⟨1, 1, 4, 7079, 6168, 9934, 9221, 4677, 4606, 11221⟩,
  ⟨1, 1, -1, 8894, 6526, 10536, 9822, 5507, 4528, 10685⟩,
  ⟨1, 1, 0, 4111, 4682, 7256, 3952, 4056, 4483, 12585⟩,
  ⟨1, 1, 0, 5160, 5538, 8518, 5476, 4059, 4582, 11389⟩,
  ⟨1, 1, 5, 4765, 5172, 8267, 5183, 4126, 4506, 12928⟩,
  ⟨1, 1, 0, 7546, 7211, 9822, 8854, 4231, 4629, 10653⟩,
  ⟨1, 1, 0, 8722, 6922, 10024, 8918, 4031, 4851, 12033⟩,
  ⟨1, 1, 9, 9397, 8177, 11023, 9368, 5476, 4146, 10015⟩,
  ⟨1, 0, 8, 11920, 10404, 9934, 10339, 8886, 6730, 6785⟩,
  ⟨1, 1, 8, 6994, 5897, 10028, 9694, 4328, 4723, 9004⟩,
  ⟨1, 1, 6, 5208, 5263, 6552, 5698, 3537, 4326, 11000⟩,
  ⟨1, 1, 5, 10895, 9436, 11066, 10721, 8010, 5542, 9507⟩,
  ⟨1, 0, -1, 4899, 6046, 8322, 7070, 4334, 4911, 6043⟩,
  ⟨1, 1, 4, 9982, 9074, 11207, 10334, 6529, 5041, 6058⟩,
  ⟨1, 1, -1, 10596, 9143, 10929, 10434, 7863, 5421, 7602⟩,
  ⟨1, 0, 3, 5055, 5681, 8796, 6408, 4075, 4639, 12301⟩,
  ⟨1, 0, 4, 5182, 5627, 9342, 6643, 3759, 4913, 11667⟩,
  ⟨1, 1, -1, 6758, 6124, 10312, 9970, 4156, 4384, 7128⟩,
  ⟨1, 1, -1, 8882, 7361, 11495, 10373, 5695, 4835, 5630⟩,
  ⟨1, 1, 8, 9743, 8568, 11531, 10503, 7082, 5279, 9958⟩,
  ⟨1, 1, -1, 4873, 5788, 9112, 8124, 4061, 4192, 10730⟩,
  ⟨1, 1, -1, 5382, 5325, 10219, 7820, 4319, 4367, 11347⟩,
  ⟨1, 0, -1, 4332, 5993, 8431, 5540, 3906, 4199, 6015⟩,
  ⟨1, 1, 4, 9456, 7826, 10048, 9039, 4916, 4726, 9275⟩,
  ⟨1, 1, 9, 10389, 8931, 10544, 10878, 7532, 5505, 5850⟩,
  ⟨1, 0, 0, 4531, 4956, 7370, 4233, 4226, 4469, 11350⟩,
  ⟨1, 0, -1, 5838, 5450, 9198, 8235, 4138, 5151, 5868⟩,
  ⟨1, 0, 7, 10352, 9064, 10965, 10709, 7236, 5384, 8774⟩,
  ⟨1, 1, -1, 8869, 7122, 10972, 10760, 4508, 4638, 5878⟩,
  ⟨1, 1, 3, 4939, 5383, 8081, 3572, 4032, 4676, 11701⟩,
  ⟨1, 1, 0, 7485, 6393, 9791, 8730, 4441, 4281, 9822⟩,
  ⟨1, 1, 5, 8314, 6825, 9543, 7465, 5512, 4374, 10690⟩,
  ⟨1, 1, 8, 9456, 8064, 9896, 9622, 5822, 4813, 9779⟩,
  ⟨1, 1, 0, 6130, 6089, 7787, 7175, 4343, 4996, 12668⟩,
  ⟨1, 1, -1, 5034, 5814, 5892, 3838, 4044, 4780, 11097⟩,
  ⟨1, 1, -1, 4779, 5508, 6884, 4213, 4092, 4928, 13040⟩,
  ⟨1, 1, 0, 5118, 5270, 5683, 3537, 3916, 4581, 11619⟩,
  ⟨1, 0, 5, 12597, 11209, 5599, 4203, 7865, 6037, 4882⟩,
  ⟨1, 1, 0, 6008, 5595, 9604, 7458, 3671, 4184, 11351⟩,
  ⟨1, 1, 6, 9068, 8009, 10296, 6011, 4197, 5119, 10038⟩,
  ⟨1, 1, -1, 6861, 5777, 9886, 8160, 4534, 4523, 8288⟩,
  ⟨1, 0, -1, 3747, 5762, 5564, 3129, 4115, 4668, 12065⟩,
  ⟨1, 1, 3, 5927, 5952, 8799, 7429, 4120, 4566, 12795⟩,
  ⟨1, 1, 0, 4781, 5719, 5748, 5352, 4116, 4457, 11208⟩,
  ⟨1, 1, 3, 5036, 5383, 8287, 6549, 4272, 4643, 12398⟩,
  ⟨1, 0, -1, 6621, 6304, 9656, 8859, 3527, 4657, 5214⟩,
  ⟨1, 1, 6, 10376, 8740, 11044, 10362, 7109, 5816, 10077⟩,
  ⟨1, 0, 5, 8463, 7817, 10877, 9915, 4127, 4486, 4966⟩,
  ⟨1, 0, 0, 5117, 5055, 7655, 5707, 3911, 4370, 10467⟩,
  ⟨1, 1, -1, 10325, 8512, 11467, 10522, 5037, 4905, 5564⟩,
  ⟨1, 1, -1, 7185, 6324, 8985, 7984, 4245, 4757, 11239⟩,
  ⟨1, 1, 0, 6141, 6118, 8440, 6524, 4102, 4827, 10124⟩,
  ⟨1, 0, 8, 5055, 5822, 8588, 6143, 4341, 4616, 10955⟩,
  ⟨1, 1, -1, 9270, 8154, 10964, 10345, 5825, 4298, 9938⟩,
  ⟨1, 1, 11, 9713, 8769, 6616, 4381, 6863, 4894, 5868⟩,
  ⟨1, 0, 0, 5756, 5467, 7013, 5510, 3920, 4447, 10364⟩,
  ⟨1, 1, 3, 7575, 6681, 9860, 9794, 4300, 4791, 10710⟩,
  ⟨1, 1, 9, 9181, 7930, 10594, 10269, 4751, 4367, 5351⟩,
  ⟨1, 1, -1, 10016, 8193, 10391, 9357, 5166, 4411, 9591⟩,
  ⟨1, 1, 1, 6807, 6450, 10723, 9932, 4295, 4438, 5568⟩,
  ⟨1, 1, 8, 11599, 10158, 8816, 9708, 9562, 7901, 10835⟩,
  ⟨1, 1, -1, 4979, 6247, 8850, 8292, 3960, 4627, 10647⟩,
  ⟨1, 1, -1, 6819, 6620, 10568, 8451, 4716, 4604, 11583⟩,
  ⟨1, 1, -1, 9493, 8378, 10991, 10232, 4968, 4286, 5244⟩,
  ⟨1, 0, 0, 6346, 6194, 10059, 8930, 4147, 4644, 9170⟩,
  ⟨1, 1, 0, 7786, 6790, 10081, 9088, 4340, 4313, 11631⟩,
  ⟨1, 1, 8, 11216, 9664, 11812, 11026, 7712, 7040, 9207⟩,
  ⟨1, 1, 8, 4886, 5464, 8860, 5484, 4276, 4874, 11153⟩,
  ⟨1, 0, -1, 7935, 6537, 10889, 9261, 3836, 4617, 10727⟩,
  ⟨1, 1, 6, 9262, 7361, 10811, 9938, 4992, 4463, 9942⟩,
  ⟨1, 1, 9, 4185, 6135, 9392, 9233, 4541, 4299, 6123⟩,
  ⟨1, 1, 8, 9644, 8502, 10175, 9732, 6506, 5697, 9238⟩,
  ⟨1, 1, -1, 5009, 5240, 9676, 6535, 3789, 4185, 9367⟩,
  ⟨1, 0, 0, 5522, 5469, 6406, 3667, 4266, 4616, 11140⟩,
  ⟨1, 0, 0, 3860, 4944, 6370, 4333, 4098, 4610, 12053⟩,
  ⟨1, 1, 10, 9528, 8589, 10540, 10254, 6452, 4873, 10411⟩,
  ⟨1, 1, 11, 9290, 8343, 11360, 10904, 6292, 4627, 7212⟩,
  ⟨1, 1, 3, 5902, 5898, 10313, 9754, 4238, 4385, 10614⟩,
  ⟨1, 1, 3, 4655, 5313, 7281, 5567, 4034, 4372, 11223⟩,
  ⟨1, 1, 7, 9578, 8055, 11229, 10781, 5608, 4736, 8829⟩,
  ⟨1, 1, 8, 9505, 8875, 10497, 9760, 5678, 4732, 10616⟩,
  ⟨1, 1, -1, 6163, 5998, 9261, 7933, 4356, 4657, 10852⟩,
  ⟨1, 1, 0, 5000, 4966, 9322, 8877, 4217, 4567, 6087⟩,
  ⟨1, 1, -1, 5180, 5976, 9335, 9706, 3688, 4629, 12583⟩,
  ⟨1, 1, 4, 4959, 5340, 9529, 9562, 4272, 4580, 9706⟩,
  ⟨1, 1, 5, 10416, 8712, 11430, 10220, 7780, 5408, 5003⟩,
  ⟨1, 1, 0, 4676, 5736, 6005, 5119, 3756, 4197, 11308⟩,
  ⟨1, 1, -1, 4247, 5127, 7898, 5131, 3988, 4547, 10966⟩,
  ⟨1, 1, 9, 10157, 9098, 11346, 10356, 6429, 4813, 5196⟩,
  ⟨1, 0, -1, 7563, 6461, 9245, 7240, 4356, 4445, 12147⟩,
  ⟨2, 1, 10, 8860, 7172, 10527, 8921, 4400, 4426, 10074⟩,
  ⟨2, 1, 4, 4517, 6237, 8202, 5289, 4013, 5069, 12997⟩,
  ⟨2, 1, 0, 4039, 5059, 8239, 5304, 4023, 4758, 12547⟩,
  ⟨2, 1, 12, 9602, 8275, 11526, 10601, 4944, 4900, 5764⟩,
  ⟨2, 1, -1, 9047, 7779, 10297, 9783, 5035, 4506, 6997⟩,
  ⟨2, 1, 6, 8968, 7569, 10571, 9845, 4427, 4437, 7465⟩,
  ⟨2, 1, -1, 8895, 7246, 10754, 9934, 5942, 4532, 10361⟩,
  ⟨2, 0, 0, 4802, 5829, 8928, 6242, 4305, 4551, 12446⟩,
  ⟨2, 1, 0, 6245, 5752, 9948, 6729, 3732, 4369, 10600⟩,
  ⟨2, 1, 8, 6700, 6352, 7934, 6749, 4802, 4204, 5423⟩,
  ⟨2, 1, 0, 5001, 5775, 8644, 7687, 3571, 4200, 12256⟩,
  ⟨2, 1, 5, 10053, 8326, 11013, 10238, 6460, 4297, 8868⟩,
  ⟨2, 1, 0, 8564, 7040, 9831, 10165, 4657, 4580, 7680⟩,
  ⟨2, 1, 5, 8026, 6722, 10918, 10101, 4131, 4178, 9038⟩,
  ⟨2, 0, 0, 4142, 5195, 5834, 3023, 4563, 4802, 12954⟩,
  ⟨2, 1, -1, 4399, 5512, 9161, 8279, 4319, 4937, 5492⟩,
  ⟨2, 0, 0, 5958, 5562, 6264, 4036, 4530, 4475, 11715⟩,
  ⟨2, 1, 5, 4972, 6031, 9858, 7540, 3719, 4590, 10722⟩,
  ⟨2, 1, -1, 9327, 8547, 10827, 10230, 7973, 5344, 5335⟩,
  ⟨2, 1, 4, 4775, 6097, 10480, 8370, 3698, 4289, 10816⟩,
  ⟨2, 1, 9, 8675, 7190, 10511, 10132, 3728, 4427, 9590⟩,
  ⟨2, 0, 0, 5156, 5561, 7611, 4702, 4519, 4611, 11996⟩,
  ⟨2, 0, 0, 8008, 7259, 10515, 10134, 4742, 4892, 9950⟩,
  ⟨2, 0, 5, 9250, 7785, 10438, 9769, 5112, 4909, 10879⟩,
  ⟨2, 1, 3, 4479, 5550, 7411, 4228, 4199, 4561, 12110⟩,
  ⟨2, 0, 0, 4300, 5079, 5414, 2536, 3609, 4473, 11590⟩,
  ⟨2, 0, -1, 4666, 6214, 6376, 3135, 4173, 5038, 11761⟩,
  ⟨2, 1, 0, 8220, 6846, 10686, 8910, 3809, 4414, 12293⟩,
  ⟨2, 1, 4, 9310, 7049, 11178, 10047, 4568, 4389, 9412⟩,
  ⟨2, 1, 7, 8238, 7171, 10785, 10810, 4441, 4651, 6449⟩,
  ⟨2, 1, -1, 4714, 4965, 8268, 5660, 3747, 4600, 11393⟩,
  ⟨2, 0, 0, 4034, 5228, 7331, 3865, 4268, 4335, 11610⟩,
  ⟨2, 1, 3, 4806, 5349, 9377, 9156, 3867, 4242, 11355⟩,
  ⟨2, 1, 5, 5634, 5454, 8047, 4872, 4044, 4418, 9434⟩,
  ⟨2, 1, -1, 7455, 6658, 9428, 5820, 4549, 4908, 10273⟩,
  ⟨2, 1, 6, 5948, 6362, 8458, 5000, 4900, 4808, 12905⟩,
  ⟨2, 1, 3, 8411, 6688, 10409, 10375, 4298, 4724, 11573⟩,
  ⟨2, 0, 0, 5475, 5794, 8077, 5707, 3456, 4512, 11596⟩,
  ⟨2, 1, 6, 7674, 6173, 9230, 8269, 4774, 3985, 10435⟩,
  ⟨2, 1, 0, 5483, 6003, 8089, 5542, 4557, 4573, 9675⟩,
  ⟨2, 1, -1, 4865, 5376, 9487, 8148, 4053, 4638, 10695⟩,
  ⟨2, 1, -1, 4794, 5836, 9216, 6799, 3978, 4104, 5199⟩,
  ⟨2, 1, 12, 8052, 7276, 9502, 8745, 4119, 4183, 10836⟩,
  ⟨2, 1, 0, 3984, 5150, 8909, 6582, 4019, 4263, 12494⟩,
  ⟨2, 1, 0, 3717, 5902, 6427, 4141, 3802, 4423, 12474⟩,
  ⟨2, 1, 4, 9513, 7643, 9552, 8566, 5908, 4842, 10794⟩,
  ⟨2, 1, 5, 5127, 5156, 9280, 7980, 3620, 4052, 11100⟩,
  ⟨2, 1, 0, 6888, 6407, 9790, 8398, 4102, 4505, 10966⟩,
  ⟨2, 0, 11, 12179, 10720, 6987, 5321, 9464, 6996, 5194⟩,
  ⟨2, 1, 4, 4718, 5754, 7219, 5479, 4450, 4571, 11719⟩,
  ⟨2, 1, 9, 5350, 5003, 8433, 4679, 4179, 4974, 12008⟩,
  ⟨2, 1, 3, 7618, 6520, 7994, 7855, 4824, 5024, 10137⟩,
  ⟨2, 1, 0, 6234, 6130, 8234, 6874, 4336, 4579, 6145⟩,
  ⟨2, 0, -1, 4465, 5894, 9708, 8256, 4532, 4787, 5297⟩,
  ⟨2, 1, 9, 7437, 6245, 10014, 9055, 3692, 4371, 10424⟩,
  ⟨2, 0, 3, 4455, 5986, 7999, 4713, 3932, 4880, 12761⟩,
  ⟨2, 1, 5, 6867, 6564, 9384, 6701, 4411, 4303, 11344⟩,
  ⟨2, 1, -1, 6336, 5992, 10310, 9133, 4327, 4158, 9307⟩,
  ⟨2, 1, -1, 4651, 6221, 8002, 6222, 4480, 4528, 11667⟩,
  ⟨2, 1, 5, 8521, 7500, 10352, 9991, 5040, 4024, 11390⟩,
  ⟨2, 1, -1, 4292, 5785, 7630, 5215, 4589, 4702, 11418⟩,
  ⟨2, 1, -1, 5570, 5694, 5895, 3470, 3780, 4546, 12388⟩,
  ⟨2, 1, -1, 4843, 6161, 8699, 8648, 4398, 4511, 10770⟩,
  ⟨2, 1, -1, 9029, 7281, 8420, 6644, 4527, 4601, 12199⟩,
  ⟨2, 0, -1, 3835, 5014, 6254, 4243, 4230, 4075, 11504⟩,
  ⟨2, 1, 0, 5762, 6026, 9358, 6396, 4513, 4889, 11094⟩,
  ⟨2, 1, 8, 5863, 6324, 9874, 8577, 3585, 4580, 11055⟩,
  ⟨2, 1, 9, 5500, 5970, 9322, 7695, 4389, 4577, 11896⟩,
  ⟨2, 0, 3, 5233, 5520, 9515, 7923, 4513, 4935, 12162⟩,
  ⟨2, 1, 5, 7447, 6559, 10405, 9624, 5051, 4476, 9267⟩,
  ⟨2, 1, 11, 11558, 10149, 6245, 4792, 8612, 6586, 4790⟩,
  ⟨2, 1, -1, 5319, 6057, 8888, 6674, 3678, 4512, 11939⟩,
  ⟨2, 1, 3, 5482, 5683, 6636, 4613, 3756, 4520, 10526⟩,
  ⟨2, 0, 5, 9552, 8578, 9671, 8945, 7245, 4723, 10728⟩,
  ⟨2, 1, 8, 8077, 7010, 10247, 9242, 4868, 4470, 10664⟩,
  ⟨2, 1, 0, 4144, 5633, 5944, 4154, 3921, 4641, 11568⟩,
  ⟨2, 1, -1, 4883, 5399, 6709, 5743, 3723, 4287, 11676⟩,
  ⟨2, 0, -1, 6271, 5569, 8414, 5793, 4814, 4554, 12531⟩,
  ⟨2, 1, 3, 7146, 6560, 9456, 7888, 4210, 5092, 10518⟩,
  ⟨2, 1, 0, 5384, 6351, 6280, 3891, 4911, 4574, 11372⟩,
  ⟨2, 1, 3, 4687, 5257, 9268, 8686, 4131, 4296, 9256⟩,
  ⟨2, 0, 0, 4575, 5361, 6328, 4378, 4228, 4434, 11116⟩,
  ⟨2, 1, 0, 5514, 6068, 9477, 7547, 3938, 4613, 12532⟩,
  ⟨2, 1, 5, 6498, 6437, 8944, 9402, 3782, 4517, 9568⟩,
  ⟨2, 1, 0, 4760, 5798, 10274, 8589, 3926, 4772, 10580⟩,
  ⟨2, 1, 0, 6729, 5246, 10338, 10342, 4143, 4423, 7344⟩,
  ⟨2, 1, 7, 7423, 6081, 10392, 8614, 4748, 4384, 10206⟩,
  ⟨2, 0, -1, 4941, 5905, 9501, 7296, 4177, 4679, 11489⟩,
  ⟨2, 0, 0, 6511, 5921, 7713, 7681, 4311, 4461, 11222⟩,
  ⟨2, 1, 3, 8831, 6730, 10096, 9295, 4604, 4167, 10735⟩,
  ⟨2, 0, 0, 7315, 5972, 8939, 7935, 4446, 4712, 11231⟩,
  ⟨2, 1, -1, 9508, 7964, 11097, 10794, 4818, 4560, 10254⟩,
  ⟨2, 1, -1, 12578, 10939, 5421, 4369, 9986, 6471, 5835⟩,
  ⟨2, 1, -1, 9112, 7262, 9740, 9099, 4767, 4649, 9988⟩,
  ⟨2, 0, 0, 4847, 4324, 5886, 4473, 4082, 4922, 10804⟩,
  ⟨2, 1, 0, 6048, 6394, 10421, 7892, 3678, 4728, 11745⟩,
  ⟨2, 1, 11, 10298, 9105, 4458, 3728, 8094, 5261, 5060⟩,
  ⟨2, 1, 0, 6165, 5568, 7685, 4831, 4127, 4054, 11881⟩,
  ⟨2, 1, -1, 5201, 6086, 8552, 8062, 4422, 4468, 11033⟩,
  ⟨2, 1, -1, 4388, 6100, 8929, 9179, 4137, 4652, 10787⟩,
  ⟨2, 1, 8, 4696, 5950, 8943, 9070, 3970, 4413, 5466⟩,
  ⟨2, 0, -1, 4594, 5009, 6049, 4301, 3889, 4250, 10913⟩,
  ⟨2, 0, 0, 6733, 5688, 8930, 8559, 4323, 4405, 10875⟩,
  ⟨2, 1, -1, 4313, 5597, 9124, 7546, 3976, 4567, 10412⟩,
  ⟨2, 1, 3, 4963, 5385, 8464, 8110, 4339, 4405, 11817⟩,
  ⟨2, 1, 0, 4472, 5209, 6047, 3684, 4462, 4110, 10930⟩,
  ⟨2, 0, 5, 6666, 6012, 9778, 9639, 4249, 4574, 5408⟩,
  ⟨2, 1, 9, 5027, 6018, 8532, 4883, 4029, 4826, 11688⟩,
  ⟨2, 1, 11, 9428, 7641, 10595, 10083, 5912, 4589, 9873⟩,
  ⟨2, 1, 7, 8077, 6962, 10692, 9272, 4898, 4667, 9801⟩,
  ⟨2, 1, 0, 4308, 5185, 6617, 4703, 4401, 4444, 11300⟩,
  ⟨2, 1, -1, 6905, 6785, 9585, 9755, 4105, 4326, 10565⟩,
  ⟨2, 0, -1, 6858, 5981, 9886, 9031, 4046, 4537, 11517⟩,
  ⟨2, 1, 7, 9510, 7604, 10703, 9978, 5762, 4903, 10080⟩,
  ⟨2, 1, 0, 5655, 5907, 9599, 7938, 3895, 4539, 12041⟩,
  ⟨2, 1, 6, 7006, 6014, 9715, 7679, 3987, 4468, 10570⟩,
  ⟨2, 1, 4, 9309, 7211, 10245, 10002, 5858, 4542, 9811⟩,
  ⟨2, 1, 0, 6928, 6103, 8507, 4652, 4564, 4900, 11790⟩,
  ⟨2, 1, 3, 5012, 5319, 10295, 8971, 4398, 4408, 11158⟩,
  ⟨2, 1, -1, 5254, 5845, 6776, 4482, 3520, 4409, 12358⟩,
  ⟨2, 1, 3, 5504, 5340, 9714, 8141, 3746, 4557, 11569⟩,
  ⟨2, 0, -1, 6189, 6925, 9321, 6544, 4194, 5088, 11561⟩,
  ⟨2, 1, 7, 8965, 6866, 11360, 10173, 5746, 4651, 10600⟩,
  ⟨2, 1, 0, 4711, 5935, 8316, 8252, 4194, 4475, 11393⟩,
  ⟨2, 1, 0, 4108, 6358, 5108, 3772, 4742, 4758, 12311⟩,
  ⟨2, 1, 8, 12174, 10513, 10767, 10282, 9890, 6599, 5226⟩,
  ⟨2, 1, 0, 5952, 5854, 9911, 9387, 4758, 4565, 8323⟩,
  ⟨2, 1, 5, 5354, 5374, 9826, 8952, 4598, 4935, 5329⟩,
  ⟨2, 1, -1, 4812, 5718, 8398, 8579, 3958, 4210, 10935⟩,
  ⟨2, 1, -1, 7023, 6484, 9090, 8015, 3640, 4456, 11895⟩,
  ⟨2, 1, 0, 4156, 5549, 9112, 7786, 4716, 4433, 9843⟩,
  ⟨2, 1, -1, 4282, 4973, 7357, 4740, 3899, 4355, 10503⟩,
  ⟨2, 1, 4, 6560, 5586, 9606, 8337, 4559, 4356, 10873⟩,
  ⟨2, 1, 6, 9179, 7762, 10501, 9559, 4598, 4492, 11140⟩,
  ⟨2, 0, -1, 4298, 5212, 7463, 4212, 4198, 4356, 10448⟩,
  ⟨2, 0, 0, 6717, 5692, 7293, 4264, 4238, 4241, 11421⟩,
  ⟨2, 1, 3, 5692, 5900, 9879, 7664, 4524, 4395, 10317⟩,
  ⟨2, 1, -1, 8534, 5957, 10178, 9644, 4223, 4530, 10545⟩,
  ⟨2, 1, -1, 4157, 5266, 8775, 5246, 4397, 4484, 11587⟩,
  ⟨2, 0, 0, 4228, 5216, 6241, 3459, 4200, 4515, 11516⟩,
  ⟨2, 0, 3, 4660, 5914, 9297, 7913, 3767, 4302, 12532⟩,
  ⟨2, 0, 9, 9319, 9140, 10784, 10822, 4994, 5163, 10713⟩,
  ⟨2, 1, 0, 5131, 5293, 9645, 7984, 3886, 4528, 10854⟩,
  ⟨2, 0, 0, 4571, 5480, 5930, 4135, 4432, 4339, 12269⟩,
  ⟨2, 1, -1, 10064, 8433, 10761, 10655, 5821, 4783, 5612⟩,
  ⟨2, 0, -1, 4453, 5516, 6415, 4588, 4123, 4724, 11994⟩,
  ⟨2, 1, 9, 10953, 9821, 10626, 10761, 9439, 6085, 6254⟩,
  ⟨2, 1, -1, 6862, 6096, 10279, 9859, 4124, 4345, 9295⟩,
  ⟨2, 1, 3, 4227, 5448, 9051, 6865, 4060, 4509, 10695⟩,
  ⟨2, 1, 3, 5311, 5543, 7987, 4478, 3711, 4642, 11364⟩,
  ⟨2, 1, 0, 4437, 6227, 7458, 4951, 3975, 4549, 12396⟩,
  ⟨2, 1, 5, 7831, 6728, 9112, 6878, 5816, 5272, 11215⟩,
  ⟨2, 1, 12, 12047, 10638, 9689, 9700, 10467, 8487, 9590⟩,
  ⟨2, 1, -1, 4583, 5913, 10107, 8954, 4037, 4249, 5530⟩,
  ⟨2, 1, 5, 7165, 6566, 10064, 8890, 4503, 5044, 12434⟩,
  ⟨2, 1, 0, 4358, 5133, 7499, 4005, 3042, 4991, 11709⟩,
  ⟨2, 1, 0, 4062, 4203, 6527, 3969, 3924, 4465, 11427⟩,
  ⟨2, 1, -1, 5327, 6334, 8357, 5303, 4209, 4712, 5797⟩,
  ⟨2, 1, 0, 4797, 5555, 9307, 5507, 3965, 4625, 11113⟩,
  ⟨2, 0, 0, 5154, 5624, 5359, 4349, 4013, 4066, 11482⟩,
  ⟨2, 1, 3, 4902, 5095, 9525, 7260, 4382, 4888, 11889⟩,
  ⟨2, 1, 0, 5237, 5775, 7343, 6393, 4231, 4303, 10048⟩,
  ⟨2, 1, 5, 9242, 7775, 9748, 9198, 5651, 4971, 10613⟩,
  ⟨2, 1, -1, 4323, 5719, 5853, 4641, 3734, 4412, 11708⟩,
  ⟨2, 1, -1, 5097, 5140, 7772, 3911, 4287, 4337, 10487⟩,
  ⟨2, 1, 3, 7781, 6617, 9105, 7329, 4784, 4695, 10085⟩,
  ⟨2, 1, 5, 10713, 9293, 11549, 11532, 8532, 7188, 6303⟩,
  ⟨2, 0, -1, 4719, 5540, 9222, 4885, 3797, 4195, 11406⟩,
  ⟨2, 0, 9, 10350, 8336, 10539, 10061, 6020, 5063, 4869⟩,
  ⟨2, 1, 5, 8454, 6806, 9908, 8721, 4707, 4321, 9828⟩,
  ⟨2, 1, 10, 6967, 6951, 10498, 9680, 4015, 4380, 5581⟩,
  ⟨2, 1, 9, 9877, 8907, 10648, 10502, 6811, 5234, 5765⟩,
  ⟨2, 1, 5, 10898, 9420, 10564, 10085, 7792, 6231, 5669⟩,
  ⟨2, 1, 3, 6937, 6077, 10060, 8801, 4655, 4432, 11001⟩,
  ⟨2, 1, -1, 5058, 6041, 9177, 7296, 4124, 4528, 12834⟩,
  ⟨2, 1, -1, 6734, 6325, 9530, 8046, 3952, 4803, 10676⟩,
  ⟨2, 0, 0, 4662, 4769, 6414, 5160, 3992, 3969, 10640⟩,
  ⟨2, 1, -1, 5284, 5788, 9853, 9824, 3895, 4873, 9398⟩,
  ⟨2, 0, -1, 4372, 6096, 5424, 3228, 3863, 4688, 12811⟩,
  ⟨2, 1, 0, 5304, 6483, 10138, 8910, 3840, 4054, 11302⟩,
  ⟨2, 1, 0, 5869, 5742, 6791, 5145, 4275, 4442, 11360⟩,
  ⟨2, 1, 0, 5833, 5462, 6120, 4158, 3523, 4148, 12311⟩,
  ⟨2, 1, -1, 5378, 5781, 8745, 6454, 4498, 4750, 12570⟩,
  ⟨2, 1, 0, 5705, 5445, 6862, 5942, 3695, 4281, 12498⟩,
  ⟨2, 1, -1, 4385, 5597, 7741, 5594, 4534, 3929, 10958⟩,
  ⟨2, 1, -1, 3998, 6015, 8950, 4807, 4103, 4497, 12154⟩,
  ⟨2, 1, -1, 4918, 5680, 8141, 7080, 3816, 4475, 11445⟩,
  ⟨2, 1, 1, 4898, 5755, 8458, 8601, 4323, 4936, 8063⟩,
  ⟨2, 1, -1, 10485, 9209, 11650, 10923, 7418, 5133, 5388⟩,
  ⟨2, 1, -1, 7365, 6459, 10073, 8728, 3728, 4146, 6345⟩,
  ⟨2, 1, 6, 6077, 6652, 9442, 7088, 4200, 4685, 10811⟩,
  ⟨2, 1, 5, 9084, 7228, 10743, 10088, 5568, 4542, 11477⟩,
  ⟨2, 1, 0, 8898, 7430, 9834, 7430, 5030, 4306, 12044⟩,
  ⟨2, 1, -1, 5044, 5418, 9220, 8184, 3519, 4532, 6667⟩,
  ⟨2, 1, -1, 12318, 10778, 9882, 8355, 9238, 7361, 8582⟩,
  ⟨2, 1, -1, 4843, 5498, 7485, 5283, 3995, 4508, 11305⟩,
  ⟨2, 0, -1, 4025, 5076, 5932, 3964, 3876, 4131, 10408⟩,
  ⟨2, 1, -1, 4344, 5813, 8407, 5386, 4270, 5074, 11535⟩,
  ⟨2, 1, -1, 6700, 6501, 11464, 8354, 4103, 5144, 10640⟩,
  ⟨2, 0, 0, 4620, 4700, 6536, 4523, 3896, 4538, 11468⟩,
  ⟨2, 1, 0, 5910, 5948, 9668, 8633, 3858, 4391, 10758⟩,
  ⟨2, 1, 0, 6401, 5461, 9565, 8490, 4569, 4145, 11090⟩,
  ⟨2, 1, 9, 6344, 6016, 8447, 8469, 4562, 4644, 11042⟩,
  ⟨2, 1, 8, 6791, 6413, 9617, 8538, 4294, 4621, 5559⟩,
  ⟨2, 0, -1, 4369, 5338, 8411, 3776, 3488, 4365, 10860⟩,
  ⟨2, 1, 4, 10003, 8733, 10443, 10406, 7207, 5654, 10417⟩,
  ⟨2, 1, 0, 4547, 5587, 9364, 7028, 4298, 4788, 12769⟩,
  ⟨2, 1, 0, 4909, 5785, 8747, 4923, 3715, 4355, 10908⟩,
  ⟨2, 0, 8, 4217, 5517, 8454, 7708, 4537, 4747, 6139⟩,
  ⟨2, 1, 0, 5299, 5002, 6448, 5455, 4275, 5262, 12703⟩,
  ⟨2, 1, 4, 4792, 5522, 10151, 9008, 4060, 4473, 11231⟩,
  ⟨2, 1, 0, 5619, 5576, 9637, 8978, 4095, 4422, 6444⟩,
  ⟨2, 0, -1, 4793, 5325, 9026, 7191, 4028, 4548, 10987⟩,
  ⟨2, 1, -1, 3667, 5519, 8624, 7061, 3910, 4658, 10894⟩,
  ⟨2, 0, -1, 6513, 5675, 10468, 10352, 4195, 4646, 5627⟩,
  ⟨2, 1, -1, 5710, 5984, 9267, 8636, 3577, 4686, 10092⟩,
  ⟨2, 1, 4, 9314, 7455, 10688, 10614, 4472, 4604, 7190⟩,
  ⟨2, 0, 0, 4875, 5428, 6312, 3888, 4169, 4832, 11860⟩,
  ⟨2, 1, -1, 5680, 5563, 10792, 10065, 4920, 4757, 10128⟩,
  ⟨2, 1, -1, 8726, 7559, 9754, 7159, 5503, 5059, 12271⟩,
  ⟨2, 1, 5, 6742, 6056, 10690, 8570, 4481, 4764, 10635⟩,
  ⟨0, 0, -1, 4544, 5875, 8017, 4410, 4101, 4192, 11458⟩,
  ⟨0, 0, -1, 4237, 5364, 5189, 3850, 4495, 4469, 10598⟩,
  ⟨0, 0, -1, 4592, 5485, 6538, 5215, 3965, 4669, 10869⟩,
  ⟨0, 0, -1, 5818, 5935, 8438, 6986, 3760, 4137, 11089⟩,
  ⟨0, 0, -1, 4557, 5674, 6380, 3998, 4010, 4557, 11030⟩,
  ⟨0, 0, -1, 5155, 4791, 6541, 4575, 3526, 4792, 11913⟩,
  ⟨0, 0, -1, 4378, 5808, 6775, 5612, 3793, 4779, 11633⟩,
  ⟨0, 0, -1, 4182, 5759, 6178, 5028, 4419, 4540, 11984⟩,
  ⟨0, 0, -1, 4142, 5195, 5879, 4029, 3655, 4324, 10114⟩,
  ⟨0, 0, -1, 5357, 5032, 6437, 4494, 4279, 4429, 11907⟩,
  ⟨0, 0, -1, 4852, 5128, 9021, 4450, 4082, 4492, 11933⟩,
  ⟨0, 0, -1, 5645, 4768, 8988, 7409, 4097, 4095, 8934⟩,
  ⟨0, 0, -1, 4526, 6149, 7610, 5366, 3969, 4217, 10540⟩,
  ⟨0, 0, -1, 4925, 5238, 5181, 4279, 3612, 4529, 12707⟩,
  ⟨0, 0, -1, 6223, 7308, 10412, 10238, 4444, 4699, 10941⟩,
  ⟨0, 0, -1, 4089, 5488, 6699, 4197, 4431, 4224, 9410⟩,
  ⟨0, 0, -1, 4966, 6092, 6150, 4617, 3748, 4335, 10821⟩,
  ⟨0, 0, -1, 4006, 5065, 7413, 5504, 4367, 4410, 12023⟩,
  ⟨0, 0, -1, 4091, 5248, 5253, 5920, 3621, 4459, 11847⟩,
  ⟨0, 0, -1, 4228, 5303, 5914, 4350, 4063, 4211, 12173⟩,
  ⟨0, 0, -1, 4598, 5019, 6020, 4039, 4554, 4413, 11494⟩,
  ⟨0, 0, -1, 5383, 5958, 7810, 4810, 4508, 4270, 8776⟩,
  ⟨0, 0, -1, 4299, 5821, 6232, 4862, 4148, 4408, 12493⟩,
  ⟨0, 0, -1, 4214, 5130, 7371, 4601, 4044, 4382, 11491⟩,
  ⟨0, 0, -1, 3749, 5071, 8299, 7996, 4244, 4128, 5580⟩,
  ⟨0, 0, -1, 4340, 4823, 7449, 4582, 3914, 4329, 11581⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : BiopsyRow -> Bool) (f : BiopsyRow -> Int) : List Int :=
  (biopsies.filter pred).map f

def isW0CD (b : BiopsyRow) : Bool := b.vis == 1
def isW0Il (b : BiopsyRow) : Bool := b.vis == 1 && b.ile == 1
def isNorm (b : BiopsyRow) : Bool := b.vis == 0
def isSES3 (b : BiopsyRow) : Bool := b.ses >= 3
def isSES6 (b : BiopsyRow) : Bool := b.ses >= 6
def isSES0 (b : BiopsyRow) : Bool := b.ses == 0
def isW0S3 (b : BiopsyRow) : Bool := b.vis == 1 && b.ses >= 3
def isW0S0 (b : BiopsyRow) : Bool := b.vis == 1 && b.ses == 0

/-- Frozen zero-shot RKR-MUC6 (identical to Proof #5, zero weights fitted to GSE112366) -/
def rkrMuc6 (b : BiopsyRow) : Int := b.s100a8 + b.s100a9 + b.lcn2 + b.duox2 + b.trem1 + b.osm
def duoxApo (b : BiopsyRow) : Int := b.duox2 - b.apoa1

theorem cohort_counts :
    biopsies.length = 388 ∧
    (biopsies.filter isW0CD).length = 141 ∧
    (biopsies.filter isW0Il).length = 110 ∧
    (biopsies.filter isNorm).length = 26 ∧
    (biopsies.filter isSES3).length = 154 ∧
    (biopsies.filter isSES6).length = 69 ∧
    (biopsies.filter isSES0).length = 97 := by
  decide

theorem task1_w0_cd_vs_normal :
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) = 6492 ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => b.s100a8)) (scoresWhere isNorm (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => b.lcn2)) (scoresWhere isNorm (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => b.duox2)) (scoresWhere isNorm (fun b => b.duox2)) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD duoxApo) (scoresWhere isNorm duoxApo) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => b.trem1)) (scoresWhere isNorm (fun b => b.trem1)) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => -b.apoa1)) (scoresWhere isNorm (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isW0CD rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0CD (fun b => b.osm)) (scoresWhere isNorm (fun b => b.osm)) := by
  decide

theorem task2_w0_ileal_cd_vs_normal :
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) = 5260 ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => b.s100a8)) (scoresWhere isNorm (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => b.lcn2)) (scoresWhere isNorm (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => b.duox2)) (scoresWhere isNorm (fun b => b.duox2)) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il duoxApo) (scoresWhere isNorm duoxApo) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => b.trem1)) (scoresWhere isNorm (fun b => b.trem1)) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => -b.apoa1)) (scoresWhere isNorm (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isW0Il rkrMuc6) (scoresWhere isNorm rkrMuc6) > mw2 (scoresWhere isW0Il (fun b => b.osm)) (scoresWhere isNorm (fun b => b.osm)) := by
  decide

theorem task3_endoscopic_ses3_vs_ses0 :
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) = 25060 ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => b.s100a8)) (scoresWhere isSES0 (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => b.lcn2)) (scoresWhere isSES0 (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => b.duox2)) (scoresWhere isSES0 (fun b => b.duox2)) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 duoxApo) (scoresWhere isSES0 duoxApo) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => b.trem1)) (scoresWhere isSES0 (fun b => b.trem1)) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => -b.apoa1)) (scoresWhere isSES0 (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isSES3 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES3 (fun b => b.osm)) (scoresWhere isSES0 (fun b => b.osm)) := by
  decide

theorem task4_severe_endoscopic_ses6_vs_ses0 :
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) = 11940 ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => b.s100a8)) (scoresWhere isSES0 (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => b.lcn2)) (scoresWhere isSES0 (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => b.duox2)) (scoresWhere isSES0 (fun b => b.duox2)) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 duoxApo) (scoresWhere isSES0 duoxApo) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => b.trem1)) (scoresWhere isSES0 (fun b => b.trem1)) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => -b.apoa1)) (scoresWhere isSES0 (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isSES6 rkrMuc6) (scoresWhere isSES0 rkrMuc6) > mw2 (scoresWhere isSES6 (fun b => b.osm)) (scoresWhere isSES0 (fun b => b.osm)) := by
  decide

theorem task5_w0_endoscopic_ses3_vs_ses0 :
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) = 3776 ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => b.s100a8)) (scoresWhere isW0S0 (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => b.lcn2)) (scoresWhere isW0S0 (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => b.duox2)) (scoresWhere isW0S0 (fun b => b.duox2)) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 duoxApo) (scoresWhere isW0S0 duoxApo) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => b.trem1)) (scoresWhere isW0S0 (fun b => b.trem1)) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => -b.apoa1)) (scoresWhere isW0S0 (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isW0S3 rkrMuc6) (scoresWhere isW0S0 rkrMuc6) > mw2 (scoresWhere isW0S3 (fun b => b.osm)) (scoresWhere isW0S0 (fun b => b.osm)) := by
  decide


end RKRCrohnsUNITI2Phase3

-- ============================================================================
-- MODULE 12_Blood_PBMC_Transcriptomics
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Non-Invasive Human Peripheral Blood (PBMC) Transcriptomics for Crohn's Disease & IBD
  Dataset: GSE3365 (Burczynski et al., Clin Cancer Res 2006; 127 human blood samples: 59 CD, 26 UC, 42 Healthy)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsBloodPBMC

/--
  One human peripheral blood (PBMC) sample from GSE3365 (GPL96).
  grp: 2 = Crohn's Disease (59), 1 = Ulcerative Colitis (26), 0 = Healthy Control (42).
  Gene values are round(1000 * log2_expression).
-/
structure BloodSample where
  grp   : Nat
  mmp9  : Int
  socs3 : Int
  trem1 : Int
  gzmk  : Int
  klrb1 : Int
  cd3e  : Int
  osm   : Int
  lcn2  : Int

def samples : List BloodSample := [
  ⟨1, 6800, 5094, 9535, 5776, 9192, 7629, 5477, 5732⟩,
  ⟨1, 6653, 3934, 8511, 8159, 10090, 7983, 3124, 6563⟩,
  ⟨1, 8768, 5425, 10014, 7978, 9290, 7648, 5990, 6022⟩,
  ⟨1, 7086, 5291, 8241, 6231, 9013, 7305, 1509, 6666⟩,
  ⟨1, 6886, 4621, 8787, 7231, 9749, 7696, 6124, 6799⟩,
  ⟨1, 6496, 4805, 8966, 7024, 9819, 7452, 5059, 7130⟩,
  ⟨1, 8087, 5855, 8870, 7395, 9582, 8108, 5905, 7004⟩,
  ⟨1, 6274, 5316, 8748, 6806, 10077, 8032, 2450, 5449⟩,
  ⟨1, 7618, 5959, 8596, 6406, 9306, 7865, 4725, 7111⟩,
  ⟨1, 6218, 4783, 9022, 6179, 10083, 7943, 5036, 5903⟩,
  ⟨1, 7080, 5525, 8476, 8179, 10299, 7943, 2139, 6739⟩,
  ⟨1, 8396, 5186, 10097, 6604, 9417, 7429, 5681, 7127⟩,
  ⟨1, 6792, 4805, 9272, 6340, 9394, 7509, 2608, 7871⟩,
  ⟨1, 7174, 4970, 9756, 6405, 8675, 7419, 4075, 7724⟩,
  ⟨1, 7175, 4441, 8732, 7543, 9104, 7710, 4470, 5770⟩,
  ⟨1, 8203, 5007, 9692, 7137, 9506, 8094, 5977, 7712⟩,
  ⟨1, 7475, 5106, 9048, 8010, 8938, 7675, 2833, 5802⟩,
  ⟨1, 7873, 4912, 10132, 7624, 9615, 7841, 5895, 6301⟩,
  ⟨1, 8938, 5970, 8866, 7774, 9922, 8198, 5592, 7051⟩,
  ⟨1, 8902, 4673, 10259, 8479, 10430, 7918, 2664, 5842⟩,
  ⟨1, 6686, 5328, 8739, 7497, 10300, 7160, 4813, 6127⟩,
  ⟨1, 6974, 5022, 8254, 7857, 9288, 7081, 1518, 8267⟩,
  ⟨1, 7094, 4337, 8295, 8467, 8970, 7843, 1854, 7616⟩,
  ⟨1, 7584, 4664, 9034, 7414, 9872, 8353, 5623, 5814⟩,
  ⟨1, 8055, 5492, 9775, 7679, 10012, 8001, 3753, 5914⟩,
  ⟨1, 7193, 5457, 10451, 6958, 10266, 7506, 5837, 5290⟩,
  ⟨2, 6724, 5296, 9747, 6010, 9713, 7533, 6198, 7010⟩,
  ⟨2, 7500, 5323, 9207, 7483, 9436, 7875, 4767, 7917⟩,
  ⟨2, 7801, 4900, 9456, 7801, 8650, 7617, 5753, 9349⟩,
  ⟨2, 6708, 5152, 10490, 6266, 9811, 7152, 5510, 8468⟩,
  ⟨2, 7094, 5309, 9218, 6882, 10117, 7239, 4228, 7558⟩,
  ⟨2, 6343, 5268, 8542, 6619, 10035, 7545, 5834, 7082⟩,
  ⟨2, 10246, 6387, 10408, 4217, 9135, 7904, 5872, 7947⟩,
  ⟨2, 6695, 4489, 8337, 5637, 9602, 7684, 1488, 6120⟩,
  ⟨2, 6529, 5262, 8855, 5421, 8680, 7069, 1257, 6577⟩,
  ⟨2, 5537, 4963, 8648, 6966, 10699, 7334, 1939, 6141⟩,
  ⟨2, 8139, 5790, 10208, 6178, 8630, 7213, 6195, 6809⟩,
  ⟨2, 9255, 5827, 10784, 6810, 8950, 7150, 5691, 6481⟩,
  ⟨2, 8608, 5819, 9991, 7639, 10326, 8155, 6898, 7002⟩,
  ⟨2, 7421, 5036, 10704, 6079, 10246, 7242, 2787, 6962⟩,
  ⟨2, 6417, 4586, 8003, 8240, 10061, 7939, 1335, 6549⟩,
  ⟨2, 8617, 5534, 9116, 6453, 9897, 7978, 1254, 7883⟩,
  ⟨2, 6342, 5439, 8553, 6772, 9598, 7715, 4482, 7738⟩,
  ⟨2, 6406, 4583, 9381, 7007, 10650, 7447, 6359, 7409⟩,
  ⟨2, 6444, 5048, 8848, 6669, 9207, 7816, 5147, 7615⟩,
  ⟨2, 9494, 6181, 9718, 5934, 7642, 7580, 5718, 7168⟩,
  ⟨2, 8888, 5835, 9815, 5573, 8563, 6638, 5867, 8324⟩,
  ⟨2, 8357, 5661, 9721, 7459, 9649, 8014, 3400, 6440⟩,
  ⟨2, 8207, 5228, 9610, 7599, 8978, 7064, 2042, 8748⟩,
  ⟨2, 7946, 5725, 10195, 6621, 9678, 7461, 5379, 7983⟩,
  ⟨2, 7435, 5424, 9126, 7229, 9473, 7686, 1857, 6177⟩,
  ⟨2, 8123, 5448, 9702, 7238, 9142, 7637, 4823, 7992⟩,
  ⟨2, 8464, 5641, 9898, 6514, 9699, 6822, 6619, 8026⟩,
  ⟨2, 10638, 5619, 10540, 7185, 8205, 7036, 6736, 8372⟩,
  ⟨2, 6878, 5196, 7723, 7463, 10449, 8200, 3958, 6634⟩,
  ⟨2, 7169, 6107, 9094, 6895, 9524, 7368, 5308, 7082⟩,
  ⟨2, 11053, 5464, 10406, 7614, 9272, 6783, 6214, 6984⟩,
  ⟨2, 6285, 4918, 7306, 8816, 9319, 7713, 2589, 6897⟩,
  ⟨2, 6821, 6132, 10685, 5887, 9404, 7267, 3862, 6484⟩,
  ⟨2, 7367, 5650, 8974, 7974, 10350, 7757, 5102, 7456⟩,
  ⟨2, 9789, 5469, 10783, 6708, 8078, 7463, 6732, 9062⟩,
  ⟨2, 7548, 5838, 9878, 5500, 7052, 6125, 3392, 7340⟩,
  ⟨2, 6814, 5353, 9921, 5787, 9626, 7763, 6165, 7776⟩,
  ⟨2, 6601, 5264, 10362, 5796, 8005, 7326, 6540, 7433⟩,
  ⟨2, 6294, 4643, 8601, 7552, 9849, 7660, 4400, 6943⟩,
  ⟨2, 7357, 4735, 8578, 7214, 8862, 7707, 2712, 8958⟩,
  ⟨2, 7134, 5458, 9438, 4552, 8368, 7228, 5363, 8206⟩,
  ⟨2, 7538, 6051, 9617, 7377, 9319, 7913, 6351, 6904⟩,
  ⟨2, 7883, 6198, 9326, 8879, 9664, 8206, 6082, 6665⟩,
  ⟨2, 9144, 6122, 11107, 7058, 9157, 7448, 6800, 7264⟩,
  ⟨2, 7131, 5405, 8859, 6116, 10305, 7278, 6058, 8044⟩,
  ⟨2, 8062, 6109, 10217, 6198, 9898, 7740, 6631, 7976⟩,
  ⟨2, 7791, 5479, 8295, 5997, 8715, 8403, 4483, 6690⟩,
  ⟨2, 8889, 6325, 9553, 7970, 8961, 8161, 6198, 7863⟩,
  ⟨2, 7621, 4867, 8287, 7576, 9200, 7911, 2450, 9705⟩,
  ⟨2, 6321, 5599, 8715, 6296, 9892, 8048, 4162, 7534⟩,
  ⟨2, 6407, 5360, 8392, 6514, 9258, 8042, 4106, 6414⟩,
  ⟨2, 6764, 5004, 7897, 5630, 8463, 8101, 2213, 6691⟩,
  ⟨2, 8513, 5520, 10177, 6441, 10201, 7311, 6205, 6625⟩,
  ⟨2, 7136, 5119, 10555, 4819, 9132, 7475, 5607, 7382⟩,
  ⟨2, 8600, 5071, 10300, 6757, 8694, 8215, 5475, 9650⟩,
  ⟨2, 7165, 5350, 9420, 7136, 9330, 7667, 6544, 8548⟩,
  ⟨2, 8976, 5571, 10240, 4946, 6982, 7265, 4120, 8479⟩,
  ⟨2, 6937, 6346, 8162, 8375, 9515, 8025, 6345, 7476⟩,
  ⟨2, 9205, 5420, 10143, 5993, 9100, 7207, 5058, 7484⟩,
  ⟨0, 6761, 5509, 8059, 7809, 10266, 7305, 5017, 6380⟩,
  ⟨0, 6461, 5039, 8389, 6068, 10195, 7270, 4578, 5953⟩,
  ⟨0, 5920, 5039, 8142, 8674, 10515, 7539, 4463, 6972⟩,
  ⟨0, 6575, 5507, 8858, 7589, 10144, 7296, 5495, 6958⟩,
  ⟨0, 6087, 4520, 6883, 9401, 10226, 8285, 1303, 5623⟩,
  ⟨0, 6328, 5447, 8267, 8993, 9923, 8413, 2200, 4899⟩,
  ⟨0, 6103, 5083, 8233, 6879, 9647, 6211, 2423, 6501⟩,
  ⟨0, 6207, 5041, 7792, 7542, 10039, 7613, 2532, 5522⟩,
  ⟨0, 5841, 4725, 7209, 8780, 10044, 8079, 189, 5814⟩,
  ⟨0, 6738, 5830, 8612, 6499, 9952, 7621, 2270, 6561⟩,
  ⟨0, 5383, 4145, 7400, 8948, 10211, 8126, 1318, 5866⟩,
  ⟨0, 6620, 5173, 8595, 6037, 8459, 7154, 4736, 6839⟩,
  ⟨0, 5702, 4245, 6650, 8236, 10395, 8220, 1458, 5684⟩,
  ⟨0, 6421, 5129, 7819, 8137, 9708, 7923, 3391, 5860⟩,
  ⟨0, 6494, 5411, 8270, 7626, 9922, 7490, 5155, 6763⟩,
  ⟨0, 5832, 5194, 6381, 8711, 10333, 7977, 650, 5221⟩,
  ⟨0, 7465, 5081, 9184, 7523, 9953, 7495, 6323, 5651⟩,
  ⟨0, 5898, 4177, 7159, 8168, 10326, 7988, 1286, 6550⟩,
  ⟨0, 6349, 5380, 9083, 7218, 10211, 7598, 5991, 6901⟩,
  ⟨0, 6076, 4919, 7373, 8773, 10898, 8063, 4989, 6406⟩,
  ⟨0, 6616, 5496, 8137, 8781, 10799, 8106, 5612, 6146⟩,
  ⟨0, 6908, 6028, 9335, 6496, 9530, 7228, 6775, 6806⟩,
  ⟨0, 6319, 4643, 7503, 8294, 10530, 8444, 2297, 5654⟩,
  ⟨0, 6393, 4952, 7670, 8894, 10910, 8046, 4357, 6348⟩,
  ⟨0, 6669, 5475, 8083, 8476, 10663, 7493, 6095, 7118⟩,
  ⟨0, 6666, 4869, 7833, 8160, 10062, 8153, 2683, 6095⟩,
  ⟨0, 6303, 5161, 8273, 8222, 10365, 7549, 6595, 5400⟩,
  ⟨0, 6560, 5141, 8498, 8240, 9813, 8129, 5415, 7112⟩,
  ⟨0, 5905, 4451, 8254, 9377, 11037, 7813, 5291, 7834⟩,
  ⟨0, 6572, 4682, 8062, 8619, 10831, 7916, 6078, 7570⟩,
  ⟨0, 7138, 3810, 8504, 7946, 9889, 7558, 4102, 8100⟩,
  ⟨0, 6800, 4822, 8578, 7791, 10084, 7640, 6551, 6098⟩,
  ⟨0, 6470, 4542, 7837, 7176, 10904, 7503, 4851, 6340⟩,
  ⟨0, 6539, 5453, 8314, 7996, 10733, 7881, 5974, 5819⟩,
  ⟨0, 6177, 4906, 7784, 7133, 10215, 7966, 3593, 5442⟩,
  ⟨0, 6119, 4354, 7814, 7534, 10490, 8087, 2510, 5645⟩,
  ⟨0, 6284, 4708, 8550, 8469, 10533, 7842, 5081, 6212⟩,
  ⟨0, 7684, 4801, 9492, 7910, 10207, 8155, 6128, 6262⟩,
  ⟨0, 6114, 5249, 8858, 8238, 10163, 7559, 5903, 5581⟩,
  ⟨0, 6672, 4791, 7733, 8436, 10493, 8058, 3779, 6419⟩,
  ⟨0, 6714, 5252, 8005, 7555, 9604, 8244, 4768, 7171⟩,
  ⟨0, 6905, 4459, 9099, 7156, 9907, 7738, 6243, 6595⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : BloodSample -> Bool) (f : BloodSample -> Int) : List Int :=
  (samples.filter pred).map f

def isCD  (s : BloodSample) : Bool := s.grp == 2
def isIBD (s : BloodSample) : Bool := s.grp == 2 || s.grp == 1
def isNI  (s : BloodSample) : Bool := s.grp == 0

/-- Equal-weight RKR-BLD6c blood myeloid-to-lymphoid ratio (zero fitted weights) -/
def rkrBld6c (s : BloodSample) : Int :=
  s.mmp9 + s.socs3 + s.trem1 - s.gzmk - s.klrb1 - s.cd3e

theorem cohort_counts :
    samples.length = 127 ∧
    (samples.filter isCD).length = 59 ∧
    (samples.filter isIBD).length = 85 ∧
    (samples.filter isNI).length = 42 := by
  decide

theorem blood_cd_vs_healthy_sweep :
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) = 4552 ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => s.trem1)) (scoresWhere isNI (fun s => s.trem1)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => -s.klrb1)) (scoresWhere isNI (fun s => -s.klrb1)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => s.mmp9)) (scoresWhere isNI (fun s => s.mmp9)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => s.lcn2)) (scoresWhere isNI (fun s => s.lcn2)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => -s.gzmk)) (scoresWhere isNI (fun s => -s.gzmk)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => s.socs3)) (scoresWhere isNI (fun s => s.socs3)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => -s.cd3e)) (scoresWhere isNI (fun s => -s.cd3e)) ∧
    mw2 (scoresWhere isCD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isCD (fun s => s.osm)) (scoresWhere isNI (fun s => s.osm)) := by
  decide

theorem blood_ibd_vs_healthy_sweep :
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) = 6458 ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => s.trem1)) (scoresWhere isNI (fun s => s.trem1)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => -s.klrb1)) (scoresWhere isNI (fun s => -s.klrb1)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => s.mmp9)) (scoresWhere isNI (fun s => s.mmp9)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => s.lcn2)) (scoresWhere isNI (fun s => s.lcn2)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => -s.gzmk)) (scoresWhere isNI (fun s => -s.gzmk)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => s.socs3)) (scoresWhere isNI (fun s => s.socs3)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => -s.cd3e)) (scoresWhere isNI (fun s => -s.cd3e)) ∧
    mw2 (scoresWhere isIBD rkrBld6c) (scoresWhere isNI rkrBld6c) > mw2 (scoresWhere isIBD (fun s => s.osm)) (scoresWhere isNI (fun s => s.osm)) := by
  decide


end RKRCrohnsBloodPBMC

-- ============================================================================
-- MODULE 13_PostOp_Surgical_Recurrence
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Post-Operative Crohn's Disease Surgical Recurrence (Rutgeerts Endoscopic Score)
  Dataset: GSE186582 (REMIND Cohort, Ngollo et al., J Crohns Colitis 2022; 325 human ileal biopsies, GPL570)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsPostOpRecurrence

/--
  One human ileal biopsy from the REMIND post-operative Crohn's cohort (GPL570).
  code: 0 = Control (25), 1 = M0 Inflamed Surgical Margin (196),
        2 = M6 Remission Rutgeerts i0/i1 (58), 3 = M6 Recurrence i2b (19), 4 = M6 Severe Recurrence i3/i4 (27).
  Genes are round(1000 * log2_expression).
-/
structure SurgicalBiopsy where
  code   : Nat
  s100a8 : Int
  s100a9 : Int
  lcn2   : Int
  duox2  : Int
  trem1  : Int
  apoa1  : Int
  cubn   : Int
  osm    : Int

def biopsies : List SurgicalBiopsy := [
  ⟨2, 6765, 6102, 10963, 6944, 3979, 14278, 8586, 4845⟩,
  ⟨1, 10143, 8528, 12382, 10885, 4980, 10132, 6143, 4828⟩,
  ⟨3, 8376, 7594, 11750, 8034, 4549, 13214, 5992, 4696⟩,
  ⟨1, 10168, 8204, 9350, 5957, 5009, 14204, 6984, 5097⟩,
  ⟨1, 13731, 12285, 5042, 4117, 8881, 4447, 5387, 5662⟩,
  ⟨2, 8166, 6936, 12560, 8288, 4322, 12515, 7194, 4822⟩,
  ⟨1, 9803, 8404, 11592, 7350, 4568, 13175, 7090, 4895⟩,
  ⟨2, 5844, 5969, 10213, 5694, 4593, 14076, 8282, 4889⟩,
  ⟨1, 12426, 10122, 10532, 8851, 5589, 10646, 5947, 5573⟩,
  ⟨0, 6417, 5655, 7850, 3967, 4602, 13600, 8817, 4799⟩,
  ⟨1, 10032, 7944, 10814, 9857, 4431, 4868, 5067, 4790⟩,
  ⟨1, 7392, 6943, 11249, 6789, 4024, 11371, 6888, 4693⟩,
  ⟨0, 6678, 6055, 6026, 4467, 4214, 14140, 10151, 4896⟩,
  ⟨1, 11759, 9723, 9707, 7247, 6395, 13517, 5445, 5091⟩,
  ⟨1, 9181, 7759, 12849, 10998, 4386, 11357, 6041, 4147⟩,
  ⟨3, 10969, 9213, 11358, 10249, 5852, 13046, 6024, 5210⟩,
  ⟨0, 5647, 5389, 5695, 3859, 4259, 13372, 9731, 4731⟩,
  ⟨0, 7498, 6744, 7173, 4672, 3682, 11017, 7659, 4566⟩,
  ⟨1, 10580, 8737, 10472, 8026, 5174, 13697, 5994, 4819⟩,
  ⟨1, 13213, 11780, 11044, 9976, 9303, 6743, 5112, 5283⟩,
  ⟨1, 7358, 6229, 6441, 4190, 3661, 13748, 9462, 4762⟩,
  ⟨3, 8078, 6448, 9254, 4870, 4242, 14227, 8495, 4601⟩,
  ⟨1, 9374, 7795, 9131, 4943, 4609, 12831, 8819, 4698⟩,
  ⟨1, 7136, 6046, 8764, 5331, 4042, 14274, 8405, 5108⟩,
  ⟨3, 7091, 6379, 10382, 8868, 4218, 14530, 8616, 5216⟩,
  ⟨0, 7972, 6740, 8345, 4431, 4140, 13830, 8513, 4932⟩,
  ⟨1, 9215, 8497, 12066, 10047, 4658, 11818, 6043, 4662⟩,
  ⟨2, 8071, 7250, 12794, 11596, 4784, 13189, 6804, 5135⟩,
  ⟨3, 8087, 7059, 10883, 8178, 4365, 14115, 8161, 4999⟩,
  ⟨1, 6743, 5690, 8842, 4676, 4841, 14247, 10661, 5000⟩,
  ⟨0, 7509, 6259, 6323, 4274, 3718, 11326, 8075, 4823⟩,
  ⟨1, 11576, 9861, 11052, 9968, 7304, 9987, 6417, 5173⟩,
  ⟨1, 11472, 9330, 13059, 11103, 6225, 12697, 6974, 4865⟩,
  ⟨1, 6525, 5670, 9120, 4235, 3662, 13130, 8293, 4836⟩,
  ⟨2, 9107, 7535, 10733, 8014, 5852, 11999, 5985, 5185⟩,
  ⟨1, 11868, 9905, 10936, 8588, 4956, 10775, 6724, 4820⟩,
  ⟨1, 13364, 11942, 5703, 4865, 9607, 7983, 5469, 5919⟩,
  ⟨4, 13643, 11900, 12492, 9710, 9418, 12870, 7288, 8150⟩,
  ⟨1, 12295, 10351, 11206, 7198, 9443, 13575, 8882, 5423⟩,
  ⟨2, 7623, 6053, 12258, 6977, 4272, 13595, 8503, 4962⟩,
  ⟨4, 10448, 8902, 11667, 8749, 5327, 12527, 7624, 4899⟩,
  ⟨1, 10473, 8352, 8886, 5353, 4991, 13379, 9712, 4733⟩,
  ⟨1, 10432, 8392, 11269, 8129, 5494, 11426, 6906, 4790⟩,
  ⟨2, 8268, 6154, 10697, 5700, 4320, 13962, 7085, 4977⟩,
  ⟨0, 6887, 5815, 7709, 3683, 4206, 13407, 10461, 4879⟩,
  ⟨1, 8752, 6904, 8658, 6086, 4575, 6624, 5724, 4898⟩,
  ⟨0, 8971, 7012, 8590, 5256, 4244, 13537, 9007, 4702⟩,
  ⟨3, 12455, 10392, 11924, 9946, 7469, 11966, 6321, 4893⟩,
  ⟨1, 9195, 7969, 11301, 8988, 5664, 12551, 7350, 4877⟩,
  ⟨1, 11816, 9834, 11837, 9382, 6947, 13272, 7219, 4796⟩,
  ⟨0, 7765, 6726, 9126, 5108, 4278, 14065, 8677, 5140⟩,
  ⟨1, 9014, 7499, 9900, 8872, 5092, 13789, 8507, 4714⟩,
  ⟨4, 7931, 7003, 11551, 7272, 3545, 6402, 5557, 5243⟩,
  ⟨1, 10081, 7957, 12254, 10160, 4315, 13421, 8473, 4742⟩,
  ⟨0, 6700, 6038, 6084, 4503, 4013, 13897, 9123, 4978⟩,
  ⟨1, 12321, 10303, 13415, 11194, 5208, 9366, 5464, 4920⟩,
  ⟨3, 11985, 9234, 13121, 10099, 5779, 11734, 5902, 5155⟩,
  ⟨1, 6719, 7281, 8424, 5334, 4509, 12948, 9273, 5159⟩,
  ⟨2, 7344, 7163, 11149, 5137, 4505, 13622, 7783, 5095⟩,
  ⟨1, 10814, 8845, 11354, 10848, 6169, 11833, 7485, 5337⟩,
  ⟨1, 14044, 13177, 5744, 4107, 9849, 5115, 5450, 6496⟩,
  ⟨2, 10953, 9461, 10663, 6767, 5323, 12617, 5737, 5242⟩,
  ⟨0, 6163, 5570, 7103, 5920, 3934, 14391, 10222, 5246⟩,
  ⟨1, 6605, 6176, 10070, 8033, 3793, 9002, 5095, 4872⟩,
  ⟨2, 7756, 6135, 8749, 5689, 4245, 13507, 8313, 4546⟩,
  ⟨3, 8220, 7001, 11944, 10260, 4530, 13258, 8081, 5047⟩,
  ⟨1, 11881, 9667, 11614, 8348, 5061, 9720, 5271, 4749⟩,
  ⟨1, 9959, 7857, 8227, 4374, 4616, 13226, 8056, 5049⟩,
  ⟨1, 9045, 7305, 9930, 7087, 4309, 11892, 6824, 4761⟩,
  ⟨1, 12885, 10917, 12157, 10645, 6431, 12236, 6723, 5228⟩,
  ⟨3, 6744, 6499, 9773, 4531, 4009, 14266, 8975, 4998⟩,
  ⟨0, 6830, 5460, 7193, 3861, 3731, 13005, 8895, 4719⟩,
  ⟨0, 6903, 6302, 9573, 4191, 4481, 13694, 8855, 4707⟩,
  ⟨1, 9070, 7750, 6531, 6286, 4135, 4986, 6008, 5089⟩,
  ⟨1, 11773, 9996, 12721, 11679, 8275, 12308, 5099, 5182⟩,
  ⟨4, 10993, 9104, 13014, 11654, 6164, 11970, 5323, 4811⟩,
  ⟨1, 11467, 9075, 11307, 9047, 6608, 12688, 5815, 4912⟩,
  ⟨0, 8552, 7129, 11498, 8148, 3886, 13184, 8377, 4633⟩,
  ⟨1, 10737, 8458, 10993, 8545, 5280, 10950, 6219, 4670⟩,
  ⟨1, 10291, 8339, 10388, 6172, 5217, 14068, 8560, 5058⟩,
  ⟨0, 6388, 5473, 7105, 4005, 3900, 13728, 9145, 4871⟩,
  ⟨2, 6930, 6517, 10209, 6844, 4411, 14309, 8320, 4920⟩,
  ⟨1, 11421, 9757, 11303, 7729, 6842, 12932, 5858, 4907⟩,
  ⟨0, 6936, 6973, 7837, 5029, 3980, 13081, 8186, 4758⟩,
  ⟨0, 7583, 6452, 8220, 4041, 4007, 13797, 7935, 4668⟩,
  ⟨4, 10688, 8745, 12021, 11474, 6168, 7456, 4961, 5173⟩,
  ⟨1, 10303, 8338, 10861, 6759, 5555, 11421, 8585, 4988⟩,
  ⟨0, 7792, 6535, 10490, 5999, 4071, 13994, 9134, 5040⟩,
  ⟨1, 12662, 11071, 12759, 11056, 7168, 8623, 5201, 5098⟩,
  ⟨2, 6175, 6616, 10174, 6234, 3964, 14400, 8637, 4967⟩,
  ⟨1, 10790, 8436, 10508, 4926, 4335, 11281, 7206, 4913⟩,
  ⟨0, 7220, 6676, 8261, 5072, 4156, 14066, 8811, 4720⟩,
  ⟨0, 7764, 6327, 7052, 3989, 3931, 10372, 5315, 4853⟩,
  ⟨3, 7887, 7097, 10814, 6111, 3821, 13438, 6954, 5140⟩,
  ⟨1, 6351, 6354, 7656, 4102, 4716, 13990, 8640, 4773⟩,
  ⟨0, 7013, 5686, 6593, 3033, 3991, 14267, 9455, 4788⟩,
  ⟨1, 6844, 5894, 8666, 4971, 4107, 14161, 9296, 5193⟩,
  ⟨4, 9508, 8226, 11461, 7337, 5094, 13461, 6259, 5306⟩,
  ⟨1, 8547, 6640, 11300, 9631, 4307, 12087, 6273, 4818⟩,
  ⟨0, 7855, 6512, 7784, 5385, 4442, 14201, 7939, 4846⟩,
  ⟨1, 10198, 8314, 12383, 10560, 5455, 13758, 7869, 5175⟩,
  ⟨2, 10352, 7691, 12028, 8159, 4395, 9514, 5929, 4997⟩,
  ⟨0, 7663, 6361, 8088, 5843, 4161, 14280, 9345, 5368⟩,
  ⟨0, 8442, 6876, 7427, 3694, 4359, 11564, 8647, 4713⟩,
  ⟨2, 8819, 7563, 10682, 8779, 4528, 14045, 8263, 4880⟩,
  ⟨1, 13464, 11959, 12329, 10984, 10269, 6519, 5333, 7440⟩,
  ⟨1, 12461, 10646, 12355, 10778, 7456, 8814, 5252, 4420⟩,
  ⟨4, 8569, 7152, 11473, 8227, 4650, 13425, 7112, 4687⟩,
  ⟨1, 13086, 11641, 8785, 7309, 9310, 12474, 5919, 5974⟩,
  ⟨4, 11341, 9589, 13091, 12170, 6042, 12229, 6843, 4915⟩,
  ⟨1, 12155, 10521, 10845, 9535, 7694, 5150, 5272, 5148⟩,
  ⟨1, 9622, 8143, 10842, 8379, 5129, 11410, 6575, 4619⟩,
  ⟨1, 11245, 9253, 5521, 4640, 4634, 4383, 5361, 4726⟩,
  ⟨1, 10157, 8015, 9988, 8323, 4637, 5115, 5117, 4991⟩,
  ⟨2, 8821, 7396, 10802, 7410, 4327, 14046, 7998, 4991⟩,
  ⟨1, 11918, 10315, 12604, 11424, 7265, 4885, 5573, 4851⟩,
  ⟨1, 11343, 9376, 10899, 9222, 7631, 9279, 6061, 4937⟩,
  ⟨2, 9360, 8082, 11856, 9266, 4953, 12777, 6181, 4729⟩,
  ⟨1, 13264, 12003, 13540, 12205, 8347, 12454, 6203, 5054⟩,
  ⟨4, 9076, 8369, 11423, 7365, 4857, 13248, 7020, 5152⟩,
  ⟨2, 5844, 6237, 8090, 4564, 4400, 14367, 9617, 4779⟩,
  ⟨1, 12252, 10289, 10202, 10180, 8484, 4999, 5752, 4969⟩,
  ⟨2, 9280, 8345, 9124, 5998, 4713, 14220, 8121, 4783⟩,
  ⟨1, 9072, 7209, 7931, 4945, 5039, 8254, 6353, 5557⟩,
  ⟨4, 11790, 10106, 10966, 8204, 6434, 13373, 7561, 6288⟩,
  ⟨1, 8088, 6747, 11809, 8136, 4439, 12079, 7527, 4712⟩,
  ⟨1, 9510, 7913, 11065, 7230, 4483, 12906, 7281, 4702⟩,
  ⟨4, 7076, 7723, 11223, 8259, 4452, 13926, 7410, 4803⟩,
  ⟨1, 7826, 6425, 10442, 8478, 4489, 11736, 8075, 4693⟩,
  ⟨1, 13271, 11425, 12067, 9908, 8975, 7740, 5926, 5009⟩,
  ⟨2, 10362, 8904, 11873, 11424, 5042, 14055, 7781, 4957⟩,
  ⟨3, 7885, 6682, 10297, 7229, 4588, 13873, 8901, 4995⟩,
  ⟨1, 14209, 13050, 5901, 4543, 9956, 5021, 5331, 5761⟩,
  ⟨2, 8379, 7403, 11849, 9088, 4690, 13857, 7268, 4900⟩,
  ⟨1, 13327, 11768, 11751, 10679, 10227, 6980, 4870, 5826⟩,
  ⟨2, 7403, 6424, 11772, 7887, 3610, 13027, 8014, 4595⟩,
  ⟨1, 10984, 8650, 11358, 10148, 7519, 7394, 5751, 4983⟩,
  ⟨1, 12935, 11429, 10073, 8210, 9096, 5700, 5105, 5769⟩,
  ⟨1, 12466, 9848, 7876, 4657, 6972, 7178, 5871, 5798⟩,
  ⟨4, 11772, 9084, 12507, 10965, 6694, 10093, 6012, 4820⟩,
  ⟨1, 9379, 7834, 8072, 7583, 4963, 7433, 6028, 5294⟩,
  ⟨1, 8086, 6468, 8561, 4405, 4917, 11446, 7342, 4545⟩,
  ⟨1, 12092, 9529, 5388, 3944, 5245, 5207, 4837, 5034⟩,
  ⟨4, 7119, 5992, 9925, 4989, 4378, 14225, 6917, 4982⟩,
  ⟨1, 13219, 11746, 12002, 10059, 8904, 4723, 5045, 5667⟩,
  ⟨1, 10846, 9315, 12923, 11842, 6286, 6336, 5415, 5024⟩,
  ⟨4, 8078, 6785, 12595, 9143, 4554, 13445, 7628, 4652⟩,
  ⟨1, 8929, 7539, 10520, 8935, 5123, 11061, 6007, 4813⟩,
  ⟨2, 7475, 6224, 11723, 9547, 4037, 13473, 7796, 5019⟩,
  ⟨1, 7779, 6605, 7773, 5726, 4327, 13966, 9734, 4973⟩,
  ⟨1, 11462, 9061, 12148, 9279, 5397, 12428, 6352, 4833⟩,
  ⟨3, 7066, 6760, 11043, 7232, 4238, 14090, 7639, 5238⟩,
  ⟨1, 9813, 7729, 11728, 10123, 5670, 13192, 6956, 4993⟩,
  ⟨1, 11224, 9707, 12619, 9432, 5457, 6036, 5654, 4693⟩,
  ⟨1, 14437, 13654, 9575, 7271, 12258, 5790, 6091, 10358⟩,
  ⟨2, 7734, 6745, 9410, 8229, 4382, 14310, 7733, 5212⟩,
  ⟨1, 9786, 8658, 11546, 10200, 5503, 7862, 5877, 4809⟩,
  ⟨4, 8458, 7951, 12398, 8118, 4209, 11539, 6421, 4678⟩,
  ⟨2, 9337, 8132, 9906, 6473, 5168, 13842, 7654, 5232⟩,
  ⟨1, 13665, 12509, 7501, 4234, 8674, 5486, 5604, 5279⟩,
  ⟨1, 11279, 9352, 12253, 8979, 5547, 10254, 5887, 4570⟩,
  ⟨1, 9566, 8172, 12377, 10185, 5075, 12612, 7481, 5043⟩,
  ⟨2, 9456, 7845, 9706, 8310, 5644, 11556, 7535, 4994⟩,
  ⟨1, 12014, 9832, 12203, 9896, 7480, 8201, 5925, 5280⟩,
  ⟨1, 9497, 7649, 11541, 7500, 4731, 9379, 5345, 4947⟩,
  ⟨1, 13657, 12224, 12985, 11464, 8711, 6362, 5759, 5870⟩,
  ⟨2, 9456, 7726, 10924, 5906, 4418, 12113, 6363, 4620⟩,
  ⟨1, 14085, 13368, 5469, 4271, 11964, 6167, 6210, 8784⟩,
  ⟨2, 8896, 7689, 10532, 4964, 4215, 12965, 8177, 5212⟩,
  ⟨1, 8295, 6900, 8173, 4050, 3833, 14355, 8136, 5129⟩,
  ⟨2, 7365, 6648, 10275, 5497, 4114, 14081, 7531, 4928⟩,
  ⟨1, 12577, 10776, 13287, 11098, 7633, 12565, 4843, 6974⟩,
  ⟨3, 6978, 6277, 9469, 4330, 4034, 13397, 8122, 4676⟩,
  ⟨1, 12965, 10939, 5202, 4704, 6511, 5244, 5947, 5168⟩,
  ⟨2, 9412, 7946, 11859, 8031, 5028, 13162, 7357, 4987⟩,
  ⟨1, 12396, 10567, 12041, 7179, 6304, 12683, 8469, 5179⟩,
  ⟨2, 8515, 6786, 10712, 6167, 4157, 13481, 6394, 4460⟩,
  ⟨1, 7566, 7496, 9932, 7006, 4578, 7668, 5989, 4640⟩,
  ⟨2, 8111, 6801, 9751, 7166, 3966, 14474, 7803, 5126⟩,
  ⟨1, 10079, 8256, 10616, 7517, 5008, 13391, 7072, 4998⟩,
  ⟨2, 10078, 8459, 11572, 8233, 4812, 13984, 7417, 5323⟩,
  ⟨1, 13835, 14010, 10704, 6759, 9069, 13096, 8394, 6613⟩,
  ⟨1, 12947, 11177, 11716, 11253, 8527, 12349, 6167, 6103⟩,
  ⟨1, 11840, 10005, 7899, 4327, 6852, 10588, 6271, 5360⟩,
  ⟨1, 10761, 8575, 9804, 6004, 6600, 12963, 7962, 5360⟩,
  ⟨2, 6605, 6783, 11518, 8089, 3948, 13408, 7766, 4647⟩,
  ⟨1, 11413, 9519, 12302, 10885, 7077, 10374, 5260, 5199⟩,
  ⟨4, 9283, 8255, 9663, 5897, 5994, 14185, 7390, 4830⟩,
  ⟨1, 13424, 12199, 7866, 5642, 8440, 6738, 5821, 5922⟩,
  ⟨1, 9735, 7815, 10070, 8431, 4119, 4285, 5347, 5021⟩,
  ⟨2, 7818, 7122, 11822, 8326, 4245, 13785, 8033, 4879⟩,
  ⟨1, 10959, 8672, 10303, 5138, 5924, 12255, 8312, 5031⟩,
  ⟨4, 7293, 6085, 11606, 6916, 4564, 13392, 8148, 4765⟩,
  ⟨2, 6615, 6726, 8652, 4154, 4156, 14460, 7895, 5086⟩,
  ⟨1, 9859, 8330, 12037, 10399, 4485, 4939, 4536, 4619⟩,
  ⟨1, 13332, 11344, 12960, 11662, 8430, 11898, 5414, 6018⟩,
  ⟨1, 7222, 6262, 8566, 4100, 3462, 4924, 5241, 4732⟩,
  ⟨2, 11881, 10112, 9041, 7294, 8103, 13537, 6455, 5194⟩,
  ⟨1, 7688, 6076, 8083, 5410, 4299, 14197, 8711, 4728⟩,
  ⟨1, 8500, 7038, 12623, 9498, 4392, 11977, 6934, 4806⟩,
  ⟨1, 12850, 10825, 11400, 8425, 4867, 13095, 6732, 4661⟩,
  ⟨4, 11420, 9595, 12218, 10843, 6054, 13712, 7124, 5319⟩,
  ⟨1, 10637, 8523, 12785, 9976, 5356, 13388, 6891, 4800⟩,
  ⟨1, 12197, 10294, 9170, 5847, 6192, 12501, 7649, 4866⟩,
  ⟨1, 13322, 11618, 5021, 4528, 7581, 4919, 5106, 5159⟩,
  ⟨1, 8529, 7101, 11375, 8371, 4451, 11859, 7144, 5183⟩,
  ⟨2, 8041, 6802, 9948, 4511, 4262, 13665, 9632, 4936⟩,
  ⟨1, 10723, 8662, 12952, 11500, 4852, 6846, 5348, 5051⟩,
  ⟨4, 7237, 5758, 10376, 6346, 3925, 14160, 9069, 4906⟩,
  ⟨2, 7197, 6250, 9957, 7448, 4298, 13752, 5819, 4823⟩,
  ⟨1, 12039, 8990, 13597, 10301, 5458, 13124, 5620, 5058⟩,
  ⟨2, 7851, 7177, 10672, 6938, 4500, 13570, 4552, 4888⟩,
  ⟨1, 11197, 9880, 11675, 9235, 6839, 7773, 4980, 4813⟩,
  ⟨1, 12360, 10059, 11336, 10196, 5808, 12367, 6928, 5231⟩,
  ⟨3, 9485, 7582, 8939, 4301, 5119, 14279, 8881, 5413⟩,
  ⟨1, 10934, 9017, 12478, 10973, 5602, 11216, 5674, 5321⟩,
  ⟨1, 10448, 9048, 9767, 4941, 4841, 13493, 6703, 5056⟩,
  ⟨2, 6415, 6097, 11379, 7995, 4042, 4796, 5441, 4847⟩,
  ⟨1, 12099, 9793, 10989, 8957, 7341, 4782, 5987, 4537⟩,
  ⟨2, 7000, 7511, 11399, 7491, 4213, 14198, 6607, 4870⟩,
  ⟨1, 10360, 8495, 11313, 9437, 5513, 10566, 5537, 4735⟩,
  ⟨1, 12470, 10590, 11419, 8698, 5460, 9029, 5124, 4718⟩,
  ⟨3, 9372, 7648, 11498, 8840, 4826, 13803, 8070, 5135⟩,
  ⟨1, 12888, 11245, 12523, 11443, 6974, 6643, 5040, 5410⟩,
  ⟨2, 9839, 8058, 10102, 7667, 4674, 14159, 7695, 4819⟩,
  ⟨1, 9134, 8357, 10973, 7324, 5048, 7158, 4895, 4849⟩,
  ⟨4, 12430, 10467, 11907, 11451, 6547, 8999, 4164, 4618⟩,
  ⟨1, 13358, 11175, 12056, 9894, 5478, 6239, 5855, 4531⟩,
  ⟨1, 12916, 11383, 11955, 10766, 8710, 9610, 4644, 5154⟩,
  ⟨2, 8108, 6724, 10248, 8949, 3757, 13978, 7686, 4750⟩,
  ⟨2, 7092, 6111, 11579, 7195, 4183, 13762, 7983, 4679⟩,
  ⟨1, 9416, 8311, 13273, 11492, 4184, 7080, 5279, 4996⟩,
  ⟨1, 9912, 7774, 12359, 8616, 4499, 9667, 6335, 4801⟩,
  ⟨1, 10308, 8672, 12288, 9030, 5006, 11305, 7400, 4846⟩,
  ⟨3, 9438, 7856, 11457, 6972, 4726, 11784, 5958, 4719⟩,
  ⟨1, 9945, 8201, 10518, 7104, 5313, 8709, 5237, 4832⟩,
  ⟨1, 7666, 6586, 11137, 6857, 4198, 13831, 7040, 5224⟩,
  ⟨2, 6968, 6170, 10751, 6873, 4776, 13401, 7569, 4718⟩,
  ⟨1, 11497, 9190, 12023, 10574, 5974, 14124, 7604, 5640⟩,
  ⟨1, 14104, 13389, 12574, 11516, 11661, 8574, 5707, 9955⟩,
  ⟨1, 12674, 11142, 10868, 8923, 8276, 4586, 5516, 5126⟩,
  ⟨1, 10893, 8992, 10373, 8453, 6074, 13071, 7202, 4897⟩,
  ⟨1, 13247, 11493, 12989, 11114, 6466, 5135, 4756, 5168⟩,
  ⟨1, 9584, 8214, 11165, 5799, 5234, 10262, 5096, 4720⟩,
  ⟨1, 11174, 9248, 12237, 10051, 4893, 11864, 5919, 5046⟩,
  ⟨2, 5911, 6090, 9560, 4268, 4522, 14228, 8872, 5278⟩,
  ⟨1, 8248, 7330, 12265, 10486, 4373, 6432, 5339, 4573⟩,
  ⟨4, 10893, 8833, 12327, 9733, 6615, 7503, 5674, 5130⟩,
  ⟨1, 11451, 8652, 12385, 10182, 5897, 7464, 5519, 4654⟩,
  ⟨1, 10281, 7830, 11275, 6382, 4266, 12258, 6430, 5099⟩,
  ⟨1, 11187, 9371, 11183, 10000, 6519, 12656, 6860, 5202⟩,
  ⟨4, 8606, 7157, 10592, 8721, 4301, 14182, 8923, 4783⟩,
  ⟨0, 8714, 7312, 9741, 7019, 4539, 12645, 7568, 4698⟩,
  ⟨1, 11520, 9732, 11989, 8583, 6505, 14210, 9632, 6131⟩,
  ⟨2, 7239, 6756, 8975, 6281, 3877, 13374, 7455, 4679⟩,
  ⟨1, 12583, 10828, 12518, 8892, 5649, 5587, 5840, 5086⟩,
  ⟨1, 8926, 7333, 11948, 11143, 4677, 8756, 5201, 4443⟩,
  ⟨2, 8149, 7565, 11181, 6698, 4146, 13945, 6882, 4903⟩,
  ⟨1, 13345, 12057, 6053, 4995, 10183, 4920, 5789, 6967⟩,
  ⟨1, 12988, 11245, 13191, 10881, 8770, 4540, 5782, 5177⟩,
  ⟨1, 10608, 8868, 13292, 10656, 5517, 10235, 5305, 4885⟩,
  ⟨2, 5768, 5320, 7918, 4035, 4237, 14266, 8246, 4576⟩,
  ⟨1, 11917, 9971, 12373, 11616, 7253, 4876, 5234, 5093⟩,
  ⟨4, 8137, 6654, 9931, 7708, 3862, 4828, 5484, 4839⟩,
  ⟨1, 10713, 8725, 12418, 10640, 6339, 6972, 5150, 5220⟩,
  ⟨2, 9472, 7930, 10451, 8098, 5285, 14395, 8279, 5186⟩,
  ⟨1, 9007, 7514, 9358, 7707, 4609, 13817, 8302, 4699⟩,
  ⟨1, 9247, 7565, 10685, 6783, 3548, 11617, 6985, 4769⟩,
  ⟨1, 11019, 9151, 11699, 9724, 6032, 6030, 5415, 4710⟩,
  ⟨1, 10119, 8183, 12385, 11861, 4882, 10395, 5667, 4820⟩,
  ⟨2, 7975, 6980, 9653, 7253, 4855, 14261, 8892, 5469⟩,
  ⟨1, 12346, 9672, 12678, 11311, 7875, 10931, 5590, 5663⟩,
  ⟨1, 13764, 12842, 10868, 8719, 11114, 4290, 5629, 6207⟩,
  ⟨3, 8758, 7618, 11941, 9315, 4715, 13610, 6478, 4677⟩,
  ⟨1, 12457, 10690, 13089, 11643, 8075, 6518, 5435, 5104⟩,
  ⟨1, 9559, 8120, 11548, 9191, 5141, 13035, 5993, 4721⟩,
  ⟨4, 11856, 10275, 12056, 10450, 6488, 12759, 6675, 5189⟩,
  ⟨1, 12250, 10490, 12643, 11350, 7314, 6399, 5691, 5148⟩,
  ⟨1, 13740, 11023, 12566, 9687, 9138, 7427, 6315, 6269⟩,
  ⟨2, 8153, 7375, 11174, 7977, 3797, 13443, 7426, 5421⟩,
  ⟨1, 12952, 10565, 13350, 12243, 7677, 5513, 5488, 5883⟩,
  ⟨1, 12864, 10863, 12926, 10429, 7894, 12638, 6762, 6677⟩,
  ⟨1, 12734, 10668, 11643, 10932, 8148, 5702, 5291, 6506⟩,
  ⟨2, 7073, 5992, 9339, 6031, 3858, 13401, 8158, 4792⟩,
  ⟨1, 11586, 9825, 11348, 10875, 5444, 5522, 5300, 4833⟩,
  ⟨4, 12414, 10555, 12266, 11097, 6519, 10590, 5491, 4976⟩,
  ⟨1, 14400, 13527, 13523, 11764, 10768, 7012, 5039, 8357⟩,
  ⟨1, 9074, 7235, 8932, 5410, 4204, 12252, 7577, 4952⟩,
  ⟨2, 5712, 5293, 8046, 4497, 4025, 14104, 9242, 5281⟩,
  ⟨1, 12395, 10769, 9225, 6776, 6955, 5216, 5666, 4849⟩,
  ⟨1, 9287, 7579, 12542, 8904, 5233, 13747, 6164, 4991⟩,
  ⟨1, 13493, 11708, 11700, 11187, 9100, 13013, 6434, 7015⟩,
  ⟨1, 11316, 9303, 12802, 10092, 4896, 12477, 6053, 4621⟩,
  ⟨1, 7070, 6144, 10195, 6606, 3821, 11068, 5884, 5010⟩,
  ⟨1, 8761, 7668, 10951, 8621, 5272, 11489, 6400, 4635⟩,
  ⟨1, 11410, 9782, 12502, 9572, 5823, 5165, 5471, 4940⟩,
  ⟨3, 12914, 11569, 12026, 10889, 8597, 13226, 6144, 6330⟩,
  ⟨1, 9676, 7914, 11466, 9288, 5130, 11791, 5602, 4827⟩,
  ⟨1, 13168, 10987, 11263, 10023, 7749, 13058, 7217, 5217⟩,
  ⟨2, 5627, 5666, 9986, 6097, 4127, 14082, 9139, 4831⟩,
  ⟨1, 10142, 8381, 12237, 10077, 6423, 12069, 7324, 5216⟩,
  ⟨1, 11785, 9919, 11473, 10196, 6741, 11607, 6915, 5153⟩,
  ⟨1, 6157, 5800, 11412, 8705, 4116, 12472, 7371, 4897⟩,
  ⟨3, 11182, 9647, 12010, 10324, 6051, 11994, 6501, 5469⟩,
  ⟨1, 12759, 11139, 12693, 11730, 8431, 5893, 5941, 5611⟩,
  ⟨1, 9000, 7451, 10343, 9677, 4024, 13232, 8226, 4734⟩,
  ⟨1, 13053, 11338, 12463, 9409, 8903, 10811, 5965, 5718⟩,
  ⟨1, 11506, 9613, 10847, 8634, 6466, 13884, 6526, 5007⟩,
  ⟨2, 13524, 12491, 9511, 8430, 8706, 5467, 4406, 6103⟩,
  ⟨1, 12448, 11179, 11302, 8841, 7405, 12951, 7414, 6689⟩,
  ⟨1, 9147, 7527, 8077, 6284, 6090, 14099, 9470, 5699⟩,
  ⟨1, 9978, 8363, 10040, 7835, 6026, 13780, 8721, 5077⟩,
  ⟨1, 11242, 9189, 12323, 9703, 5722, 12524, 5794, 4687⟩,
  ⟨1, 8120, 6743, 11148, 9645, 4422, 13313, 7173, 4737⟩,
  ⟨1, 11670, 9555, 12064, 10487, 5806, 7792, 5221, 4903⟩,
  ⟨4, 6798, 6232, 9558, 6174, 4306, 14035, 7082, 4768⟩,
  ⟨1, 9924, 7943, 13601, 9369, 4969, 7911, 5545, 5147⟩,
  ⟨1, 6055, 5378, 10104, 9166, 3895, 12909, 6091, 4613⟩,
  ⟨1, 11171, 8969, 12116, 9597, 5099, 11905, 5243, 4885⟩,
  ⟨2, 7690, 6925, 10440, 8959, 3906, 13879, 8209, 5047⟩,
  ⟨4, 8348, 7768, 9928, 4509, 4257, 13660, 6097, 5100⟩,
  ⟨1, 7789, 6433, 9164, 5361, 4386, 14358, 7507, 4833⟩,
  ⟨1, 12186, 10593, 10954, 10097, 8273, 4001, 5753, 5537⟩,
  ⟨2, 7580, 6686, 11408, 8402, 4510, 14324, 8235, 4924⟩,
  ⟨1, 11953, 10479, 11606, 11757, 7326, 9339, 5452, 5299⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : SurgicalBiopsy -> Bool) (f : SurgicalBiopsy -> Int) : List Int :=
  (biopsies.filter pred).map f

def isCtrl  (b : SurgicalBiopsy) : Bool := b.code == 0
def isM0I   (b : SurgicalBiopsy) : Bool := b.code == 1
def isM6Rem (b : SurgicalBiopsy) : Bool := b.code == 2
def isM6Rec (b : SurgicalBiopsy) : Bool := b.code == 3 || b.code == 4
def isM6Sev (b : SurgicalBiopsy) : Bool := b.code == 4

/-- Equal-weight RKR-POSTOP7 mucosal inflammation vs ileal absorption balance (zero fitted weights) -/
def rkrPostOp7 (b : SurgicalBiopsy) : Int :=
  b.s100a8 + b.s100a9 + b.lcn2 + b.duox2 + b.trem1 - b.apoa1 - b.cubn

def duoxApo (b : SurgicalBiopsy) : Int := b.duox2 - b.apoa1

theorem cohort_counts :
    biopsies.length = 325 ∧
    (biopsies.filter isCtrl).length = 25 ∧
    (biopsies.filter isM0I).length = 196 ∧
    (biopsies.filter isM6Rem).length = 58 ∧
    (biopsies.filter isM6Rec).length = 46 ∧
    (biopsies.filter isM6Sev).length = 27 := by
  decide

theorem task1_m0_inflamed_vs_ctrl :
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) = 9458 ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => b.s100a8)) (scoresWhere isCtrl (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I duoxApo) (scoresWhere isCtrl duoxApo) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => b.lcn2)) (scoresWhere isCtrl (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => b.trem1)) (scoresWhere isCtrl (fun b => b.trem1)) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => b.duox2)) (scoresWhere isCtrl (fun b => b.duox2)) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => -b.apoa1)) (scoresWhere isCtrl (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isM0I rkrPostOp7) (scoresWhere isCtrl rkrPostOp7) > mw2 (scoresWhere isM0I (fun b => b.osm)) (scoresWhere isCtrl (fun b => b.osm)) := by
  decide

theorem task2_m6_recurrence_vs_remission :
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) = 3722 ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => b.s100a8)) (scoresWhere isM6Rem (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec duoxApo) (scoresWhere isM6Rem duoxApo) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => b.lcn2)) (scoresWhere isM6Rem (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => b.trem1)) (scoresWhere isM6Rem (fun b => b.trem1)) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => b.duox2)) (scoresWhere isM6Rem (fun b => b.duox2)) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => -b.apoa1)) (scoresWhere isM6Rem (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isM6Rec rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Rec (fun b => b.osm)) (scoresWhere isM6Rem (fun b => b.osm)) := by
  decide

theorem task3_m6_severe_recurrence_vs_remission :
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) = 2392 ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => b.s100a8)) (scoresWhere isM6Rem (fun b => b.s100a8)) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev duoxApo) (scoresWhere isM6Rem duoxApo) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => b.lcn2)) (scoresWhere isM6Rem (fun b => b.lcn2)) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => b.trem1)) (scoresWhere isM6Rem (fun b => b.trem1)) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => b.duox2)) (scoresWhere isM6Rem (fun b => b.duox2)) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => -b.apoa1)) (scoresWhere isM6Rem (fun b => -b.apoa1)) ∧
    mw2 (scoresWhere isM6Sev rkrPostOp7) (scoresWhere isM6Rem rkrPostOp7) > mw2 (scoresWhere isM6Sev (fun b => b.osm)) (scoresWhere isM6Rem (fun b => b.osm)) := by
  decide


end RKRCrohnsPostOpRecurrence

-- ============================================================================
-- MODULE 14_ZeroShot_Peds_Rectal_RNAseq
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Blind Zero-Shot Transfer of Frozen RKR-MUC6 to Pediatric Rectal Illumina RNA-seq (CD, IBD & Ileal CD)
  Dataset: GSE117993 (Haberman et al., Nat Commun 2019; 190 treatment-naive pediatric rectal biopsies, RNA-seq)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsPedsRectalRNAseq

/--
  One treatment-naive pediatric rectal biopsy from GSE117993 (Illumina RNA-seq, log2(1 + CPM) * 1000).
  grp: 0 = Control (55), 1 = UC (43), 2 = Colonic CD (32), 3 = Ileal CD (60).
-/
structure ChildRectalRow where
  grp    : Nat
  s100a8 : Int
  s100a9 : Int
  lcn2   : Int
  duox2  : Int
  trem1  : Int
  osm    : Int
  apoa1  : Int

def children : List ChildRectalRow := [
  ⟨2, 6561, 7678, 8900, 9287, 3292, 2842, 107⟩,
  ⟨2, 5663, 7429, 11048, 11162, 2971, 2466, 288⟩,
  ⟨2, 1125, 2370, 6770, 3566, 1079, 1215, 2788⟩,
  ⟨2, 2628, 4360, 10037, 9002, 1430, 1375, 583⟩,
  ⟨2, 2360, 4139, 9175, 7534, 1282, 1133, 398⟩,
  ⟨2, 511, 2504, 7598, 6769, 191, 511, 3988⟩,
  ⟨2, 1485, 2725, 7322, 3810, 509, 885, 145⟩,
  ⟨2, 3285, 4749, 10357, 9667, 1412, 1857, 433⟩,
  ⟨2, 3797, 5140, 10061, 8004, 1755, 2847, 0⟩,
  ⟨2, 3164, 4602, 8792, 8777, 1352, 1564, 183⟩,
  ⟨2, 3431, 5271, 10418, 8852, 1161, 1661, 389⟩,
  ⟨2, 2439, 3078, 6660, 7508, 1819, 2343, 507⟩,
  ⟨2, 3383, 5065, 9184, 8289, 2184, 2139, 2293⟩,
  ⟨2, 8974, 10093, 10207, 9401, 6409, 7952, 94⟩,
  ⟨2, 7404, 8568, 11116, 11173, 5618, 6647, 86⟩,
  ⟨2, 1634, 2951, 5543, 4686, 325, 325, 224⟩,
  ⟨2, 8500, 9776, 9585, 9140, 6724, 7815, 136⟩,
  ⟨2, 1303, 2959, 7727, 5565, 226, 538, 294⟩,
  ⟨2, 2452, 4228, 7921, 7952, 210, 1271, 394⟩,
  ⟨2, 3022, 4618, 10419, 9123, 1517, 2457, 630⟩,
  ⟨2, 4719, 5807, 9733, 9261, 2601, 1821, 358⟩,
  ⟨2, 6789, 8163, 11216, 10288, 2903, 2233, 1140⟩,
  ⟨2, 2583, 4618, 8125, 7913, 1020, 1215, 0⟩,
  ⟨2, 9180, 10488, 7231, 7420, 7459, 7262, 115⟩,
  ⟨2, 1140, 2504, 8690, 8830, 993, 437, 191⟩,
  ⟨2, 2171, 3998, 8487, 3884, 975, 1362, 312⟩,
  ⟨2, 2798, 4346, 8729, 8017, 1268, 1638, 469⟩,
  ⟨2, 7038, 8084, 9640, 9231, 4561, 4113, 579⟩,
  ⟨2, 5951, 7145, 10218, 10467, 3893, 3753, 405⟩,
  ⟨2, 7653, 8842, 9273, 10026, 5019, 6012, 217⟩,
  ⟨2, 3447, 5344, 9866, 10162, 2343, 1407, 151⟩,
  ⟨2, 2121, 3838, 7603, 6789, 1543, 1822, 468⟩,
  ⟨3, 703, 2976, 5929, 3970, 818, 1678, 292⟩,
  ⟨3, 4970, 6661, 10898, 11468, 2993, 3064, 642⟩,
  ⟨3, 878, 2432, 6231, 4428, 0, 394, 2688⟩,
  ⟨3, 2983, 5494, 9659, 8986, 1478, 3491, 162⟩,
  ⟨3, 1144, 2255, 8174, 6808, 0, 714, 439⟩,
  ⟨3, 1195, 3242, 10190, 9535, 112, 312, 0⟩,
  ⟨3, 7499, 8487, 11350, 11524, 4370, 4557, 173⟩,
  ⟨3, 873, 2780, 8140, 8052, 187, 502, 128⟩,
  ⟨3, 475, 1898, 5328, 5137, 134, 664, 257⟩,
  ⟨3, 3359, 4684, 8030, 6670, 1193, 1486, 0⟩,
  ⟨3, 1597, 3080, 7540, 6992, 856, 1094, 112⟩,
  ⟨3, 1075, 3086, 7532, 3854, 227, 595, 118⟩,
  ⟨3, 3029, 4642, 9781, 9517, 795, 1909, 545⟩,
  ⟨3, 2660, 3636, 6786, 3565, 1859, 1910, 178⟩,
  ⟨3, 2357, 4121, 6762, 3224, 459, 459, 1930⟩,
  ⟨3, 8711, 9737, 9491, 8446, 5901, 6967, 1856⟩,
  ⟨3, 5425, 6735, 9743, 9885, 2835, 3261, 0⟩,
  ⟨3, 3340, 4816, 9396, 9526, 1872, 2729, 273⟩,
  ⟨3, 580, 1646, 7068, 3779, 717, 1029, 261⟩,
  ⟨3, 3729, 5174, 9431, 8869, 1851, 3033, 98⟩,
  ⟨3, 2320, 3771, 8334, 4136, 1276, 2433, 94⟩,
  ⟨3, 3452, 5038, 8414, 8217, 1399, 1466, 0⟩,
  ⟨3, 2230, 3602, 8377, 8216, 930, 1752, 2654⟩,
  ⟨3, 3517, 4868, 8562, 7943, 2077, 1438, 260⟩,
  ⟨3, 1916, 3341, 7608, 6082, 746, 1105, 346⟩,
  ⟨3, 4398, 5495, 9876, 9292, 1586, 1551, 1403⟩,
  ⟨3, 2828, 3878, 8418, 6846, 808, 1537, 263⟩,
  ⟨3, 2058, 3689, 9806, 8158, 819, 576, 467⟩,
  ⟨3, 3409, 4680, 4856, 5713, 2963, 3604, 0⟩,
  ⟨3, 1478, 2747, 7512, 5607, 674, 308, 0⟩,
  ⟨3, 8901, 10030, 9023, 7122, 5843, 7237, 293⟩,
  ⟨3, 3567, 4785, 8442, 8675, 2398, 1728, 236⟩,
  ⟨3, 6903, 8080, 10555, 10382, 4011, 4801, 1070⟩,
  ⟨3, 1370, 2885, 6575, 3024, 684, 1115, 129⟩,
  ⟨3, 3375, 4964, 8162, 7339, 1490, 3154, 0⟩,
  ⟨3, 2810, 4178, 7145, 5712, 1242, 2196, 1436⟩,
  ⟨3, 2172, 3496, 7748, 5393, 618, 1279, 237⟩,
  ⟨3, 4615, 5766, 9253, 9412, 1798, 2336, 446⟩,
  ⟨3, 3481, 4708, 8160, 6811, 1484, 2635, 151⟩,
  ⟨3, 1789, 3998, 9640, 7107, 987, 167, 576⟩,
  ⟨3, 3842, 5075, 8461, 8279, 1925, 2285, 404⟩,
  ⟨3, 1598, 2441, 8008, 6414, 293, 536, 104⟩,
  ⟨3, 4741, 6112, 9268, 8348, 2276, 2311, 0⟩,
  ⟨3, 1612, 3433, 6556, 4757, 1877, 2212, 96⟩,
  ⟨3, 2031, 3372, 7466, 6260, 1183, 2294, 125⟩,
  ⟨3, 3653, 5186, 10142, 8131, 814, 814, 148⟩,
  ⟨3, 487, 2039, 5718, 4577, 767, 586, 487⟩,
  ⟨3, 6013, 7311, 10582, 8603, 1720, 2123, 235⟩,
  ⟨3, 118, 1342, 5411, 6867, 118, 329, 0⟩,
  ⟨3, 3625, 5105, 8686, 8064, 2195, 1033, 151⟩,
  ⟨3, 1821, 3235, 7490, 6589, 861, 1100, 0⟩,
  ⟨3, 4334, 5722, 8329, 8681, 2866, 2618, 386⟩,
  ⟨3, 1117, 2775, 7226, 3784, 416, 586, 323⟩,
  ⟨3, 4723, 6192, 10553, 9819, 2715, 1774, 569⟩,
  ⟨3, 4061, 5631, 9814, 9692, 2484, 992, 1674⟩,
  ⟨3, 4931, 6703, 11288, 8819, 1446, 2372, 932⟩,
  ⟨3, 2564, 4147, 9011, 7821, 1569, 819, 285⟩,
  ⟨3, 2556, 3792, 8664, 8418, 1054, 1197, 100⟩,
  ⟨3, 3557, 5149, 8638, 7904, 2268, 1949, 0⟩,
  ⟨3, 4054, 5127, 9711, 8736, 2433, 2540, 274⟩,
  ⟨0, 653, 1682, 6042, 3402, 653, 926, 3833⟩,
  ⟨0, 932, 3235, 5835, 4009, 1214, 801, 114⟩,
  ⟨0, 356, 1697, 4866, 2148, 433, 433, 433⟩,
  ⟨0, 256, 1815, 5685, 2640, 0, 0, 1237⟩,
  ⟨0, 606, 2091, 4051, 4057, 834, 780, 258⟩,
  ⟨0, 573, 1590, 5652, 4058, 449, 842, 3034⟩,
  ⟨0, 647, 2030, 4949, 4026, 249, 2516, 1005⟩,
  ⟨0, 505, 2169, 5684, 3568, 247, 407, 356⟩,
  ⟨0, 1103, 3060, 7890, 5960, 533, 468, 0⟩,
  ⟨0, 1185, 3894, 7790, 3134, 0, 510, 510⟩,
  ⟨0, 551, 3062, 9254, 7094, 355, 803, 128⟩,
  ⟨0, 373, 1982, 5443, 3357, 479, 259, 479⟩,
  ⟨0, 973, 4089, 7898, 3678, 311, 445, 3102⟩,
  ⟨0, 156, 2866, 7288, 5267, 156, 156, 0⟩,
  ⟨0, 623, 2120, 5447, 3202, 405, 1328, 0⟩,
  ⟨0, 1152, 2496, 5177, 3555, 0, 574, 0⟩,
  ⟨0, 797, 1683, 6789, 4676, 0, 797, 317⟩,
  ⟨0, 220, 2306, 5437, 1286, 497, 497, 617⟩,
  ⟨0, 632, 2297, 7003, 7363, 426, 350, 96⟩,
  ⟨0, 800, 3160, 4822, 3635, 290, 1027, 531⟩,
  ⟨0, 367, 2803, 6424, 5375, 133, 471, 133⟩,
  ⟨0, 1230, 2737, 6587, 4033, 99, 191, 99⟩,
  ⟨0, 92, 1288, 4684, 4908, 336, 259, 1776⟩,
  ⟨0, 571, 2609, 7258, 3516, 0, 571, 1433⟩,
  ⟨0, 603, 2145, 5591, 2305, 272, 272, 272⟩,
  ⟨0, 460, 2287, 4815, 3763, 88, 524, 393⟩,
  ⟨0, 253, 1229, 4937, 3616, 0, 401, 2673⟩,
  ⟨0, 413, 1788, 6794, 4439, 675, 1410, 93⟩,
  ⟨0, 1995, 4334, 8379, 8252, 837, 394, 305⟩,
  ⟨0, 759, 2686, 6933, 3336, 375, 481, 2125⟩,
  ⟨0, 477, 836, 5334, 4955, 0, 372, 135⟩,
  ⟨0, 2098, 3268, 4886, 3423, 739, 1498, 0⟩,
  ⟨0, 1916, 4166, 6246, 3268, 1434, 1842, 863⟩,
  ⟨0, 266, 1819, 5856, 5309, 590, 590, 266⟩,
  ⟨0, 667, 3393, 6815, 5051, 575, 1122, 2240⟩,
  ⟨0, 855, 2812, 7003, 4419, 344, 344, 925⟩,
  ⟨0, 724, 2349, 5188, 3094, 640, 640, 3078⟩,
  ⟨0, 673, 2877, 6792, 6987, 92, 338, 261⟩,
  ⟨0, 1057, 3316, 5676, 2162, 471, 2004, 301⟩,
  ⟨0, 1226, 3296, 5255, 4784, 960, 1998, 395⟩,
  ⟨0, 395, 1727, 6215, 3992, 0, 880, 609⟩,
  ⟨0, 1906, 2720, 4607, 3659, 1302, 1006, 632⟩,
  ⟨0, 309, 1949, 5555, 2035, 966, 0, 0⟩,
  ⟨0, 409, 1942, 7291, 5621, 523, 409, 523⟩,
  ⟨0, 467, 1826, 7430, 5458, 89, 919, 2905⟩,
  ⟨0, 675, 2938, 6395, 6227, 483, 762, 377⟩,
  ⟨0, 170, 2207, 7138, 6207, 459, 170, 170⟩,
  ⟨0, 336, 2303, 5366, 4236, 121, 433, 689⟩,
  ⟨0, 966, 2605, 6702, 4862, 886, 1184, 145⟩,
  ⟨0, 578, 2174, 4519, 2710, 692, 1984, 168⟩,
  ⟨0, 93, 1645, 4528, 2240, 340, 93, 262⟩,
  ⟨0, 689, 2316, 6693, 6437, 106, 545, 756⟩,
  ⟨0, 665, 1777, 6477, 4729, 116, 504, 116⟩,
  ⟨0, 883, 3055, 4341, 4470, 883, 435, 190⟩,
  ⟨0, 2442, 4397, 6874, 6691, 2254, 1583, 736⟩,
  ⟨1, 4824, 7011, 10352, 9818, 3691, 2997, 1019⟩,
  ⟨1, 5209, 6498, 10996, 9338, 1946, 1946, 6894⟩,
  ⟨1, 4355, 6889, 10789, 8133, 2009, 1216, 3831⟩,
  ⟨1, 4831, 6576, 9870, 8847, 2640, 2202, 0⟩,
  ⟨1, 3470, 5152, 9337, 8173, 1408, 1715, 306⟩,
  ⟨1, 3703, 5234, 9008, 8914, 1965, 1373, 272⟩,
  ⟨1, 6878, 8755, 11889, 10086, 2941, 2877, 381⟩,
  ⟨1, 5555, 6641, 11256, 9824, 2312, 2128, 136⟩,
  ⟨1, 4565, 5969, 9928, 10150, 3052, 3170, 394⟩,
  ⟨1, 7202, 8468, 11280, 9735, 3766, 3245, 198⟩,
  ⟨1, 1742, 3468, 8171, 6972, 634, 1250, 3860⟩,
  ⟨1, 1668, 2792, 8617, 9537, 976, 1294, 0⟩,
  ⟨1, 1850, 3727, 9976, 9131, 1685, 1358, 2370⟩,
  ⟨1, 6600, 7747, 10698, 9865, 3347, 3064, 564⟩,
  ⟨1, 2127, 4013, 10529, 9614, 1424, 881, 357⟩,
  ⟨1, 5261, 7337, 11381, 11402, 3817, 3993, 1171⟩,
  ⟨1, 6986, 8290, 10984, 10266, 4635, 4342, 173⟩,
  ⟨1, 8857, 9896, 11380, 11388, 5400, 4801, 182⟩,
  ⟨1, 1624, 3184, 9839, 8813, 1029, 1190, 3078⟩,
  ⟨1, 5772, 6966, 12318, 10526, 2325, 2637, 526⟩,
  ⟨1, 3740, 6152, 10942, 10229, 1759, 1526, 283⟩,
  ⟨1, 3881, 5928, 10482, 10328, 1881, 2183, 717⟩,
  ⟨1, 5756, 7828, 10488, 8259, 2357, 1595, 855⟩,
  ⟨1, 5898, 7427, 11488, 10802, 4402, 4698, 379⟩,
  ⟨1, 4488, 5609, 10421, 10083, 2459, 2755, 1935⟩,
  ⟨1, 5406, 6743, 10284, 11145, 3241, 2894, 515⟩,
  ⟨1, 5472, 6757, 9766, 10737, 3910, 4131, 1691⟩,
  ⟨1, 6378, 7304, 10419, 10446, 3591, 3840, 1304⟩,
  ⟨1, 5250, 6687, 10844, 11371, 3041, 3151, 3753⟩,
  ⟨1, 1270, 3104, 8323, 8235, 816, 816, 407⟩,
  ⟨1, 5392, 6810, 10616, 10523, 3119, 3691, 225⟩,
  ⟨1, 5052, 6787, 9740, 9866, 3285, 3285, 322⟩,
  ⟨1, 6628, 8032, 11537, 10967, 3011, 2913, 341⟩,
  ⟨1, 7146, 8579, 10442, 10866, 4937, 5214, 117⟩,
  ⟨1, 7164, 8163, 10510, 10318, 3417, 2992, 111⟩,
  ⟨1, 7389, 8334, 10414, 10019, 3925, 3517, 1521⟩,
  ⟨1, 851, 2036, 3817, 3546, 298, 298, 1505⟩,
  ⟨1, 5850, 7368, 9943, 9885, 4166, 3883, 228⟩,
  ⟨1, 4297, 6068, 11261, 8887, 2070, 1647, 1099⟩,
  ⟨1, 8296, 9170, 8557, 8659, 6170, 6275, 495⟩,
  ⟨1, 4835, 6468, 10323, 9914, 1474, 1812, 188⟩,
  ⟨1, 1591, 3086, 8214, 8316, 645, 717, 488⟩,
  ⟨1, 6821, 8297, 11008, 10674, 5646, 5676, 188⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : ChildRectalRow -> Bool) (f : ChildRectalRow -> Int) : List Int :=
  (children.filter pred).map f

def isCtrl  (c : ChildRectalRow) : Bool := c.grp == 0
def isIBD   (c : ChildRectalRow) : Bool := c.grp >= 1
def isCD    (c : ChildRectalRow) : Bool := c.grp == 2 || c.grp == 3
def isIleal (c : ChildRectalRow) : Bool := c.grp == 3

/-- Frozen zero-shot RKR-MUC6 (identical to Proof #5 & Proof #11, zero refitting to RNA-seq) -/
def rkrMuc6 (c : ChildRectalRow) : Int := c.s100a8 + c.s100a9 + c.lcn2 + c.duox2 + c.trem1 + c.osm
def duoxApo (c : ChildRectalRow) : Int := c.duox2 - c.apoa1

theorem cohort_counts :
    children.length = 190 ∧
    (children.filter isCtrl).length = 55 ∧
    (children.filter isIBD).length = 135 ∧
    (children.filter isCD).length = 92 ∧
    (children.filter isIleal).length = 60 := by
  decide

theorem task1_cd_vs_ctrl_sweep :
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) = 9422 ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD (fun c => c.s100a8)) (scoresWhere isCtrl (fun c => c.s100a8)) ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD (fun c => c.lcn2)) (scoresWhere isCtrl (fun c => c.lcn2)) ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD (fun c => c.duox2)) (scoresWhere isCtrl (fun c => c.duox2)) ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD duoxApo) (scoresWhere isCtrl duoxApo) ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD (fun c => c.trem1)) (scoresWhere isCtrl (fun c => c.trem1)) ∧
    mw2 (scoresWhere isCD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isCD (fun c => c.osm)) (scoresWhere isCtrl (fun c => c.osm)) := by
  decide

theorem task2_ibd_vs_ctrl_sweep :
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) = 14042 ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD (fun c => c.s100a8)) (scoresWhere isCtrl (fun c => c.s100a8)) ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD (fun c => c.lcn2)) (scoresWhere isCtrl (fun c => c.lcn2)) ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD (fun c => c.duox2)) (scoresWhere isCtrl (fun c => c.duox2)) ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD duoxApo) (scoresWhere isCtrl duoxApo) ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD (fun c => c.trem1)) (scoresWhere isCtrl (fun c => c.trem1)) ∧
    mw2 (scoresWhere isIBD rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIBD (fun c => c.osm)) (scoresWhere isCtrl (fun c => c.osm)) := by
  decide

theorem task3_ileal_cd_from_rectum_sweep :
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) = 6050 ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal (fun c => c.s100a8)) (scoresWhere isCtrl (fun c => c.s100a8)) ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal (fun c => c.lcn2)) (scoresWhere isCtrl (fun c => c.lcn2)) ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal (fun c => c.duox2)) (scoresWhere isCtrl (fun c => c.duox2)) ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal duoxApo) (scoresWhere isCtrl duoxApo) ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal (fun c => c.trem1)) (scoresWhere isCtrl (fun c => c.trem1)) ∧
    mw2 (scoresWhere isIleal rkrMuc6) (scoresWhere isCtrl rkrMuc6) > mw2 (scoresWhere isIleal (fun c => c.osm)) (scoresWhere isCtrl (fun c => c.osm)) := by
  decide


end RKRCrohnsPedsRectalRNAseq

-- ============================================================================
-- MODULE 15_Stool_Metatranscriptomics
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Human Stool Metatranscriptomics (Active Microbial RNA Pathways) in Crohn's Disease & IBD
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 735 stool RNA profiles, 104 unique subjects)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsMetatranscriptomics

/--
  One unique human subject from HMP2/IBDMDB stool metatranscriptomics (104 subjects: 50 CD, 28 UC, 26 non-IBD).
  grp: 2 = Crohn's Disease, 1 = Ulcerative Colitis, 0 = non-IBD control.
  b_* = baseline visit round(1000 * log10(1 + 1e6 * relab)).
  m_* = longitudinal subject mean across all stool RNA profiles.
-/
structure SubjectMTX where
  grp   : Nat
  b_p1  : Int
  b_p2  : Int
  b_p3  : Int
  b_n1  : Int
  b_n2  : Int
  b_n3  : Int
  b_n4  : Int
  b_n5  : Int
  m_p1  : Int
  m_p2  : Int
  m_p3  : Int
  m_n1  : Int
  m_n2  : Int
  m_n3  : Int
  m_n4  : Int
  m_n5  : Int

def subjects : List SubjectMTX := [
  ⟨2, 4252, 3558, 0, 0, 3255, 2925, 0, 0, 3808, 3438, 1436, 1880, 3752, 3352, 989, 532⟩,
  ⟨2, 3938, 3915, 1977, 0, 0, 3354, 0, 0, 4019, 3663, 1261, 0, 1472, 838, 0, 0⟩,
  ⟨1, 4037, 3717, 0, 3668, 3059, 0, 3991, 0, 4066, 3660, 0, 3440, 2391, 1608, 3975, 0⟩,
  ⟨1, 3814, 3549, 0, 0, 3474, 3822, 3053, 3228, 3928, 3460, 1056, 2403, 2952, 3609, 2826, 1103⟩,
  ⟨1, 3777, 0, 3003, 0, 3692, 0, 3345, 0, 3833, 2843, 2047, 2681, 3586, 1250, 3455, 902⟩,
  ⟨1, 4270, 3629, 2656, 3353, 3056, 3343, 3536, 0, 4111, 3557, 1654, 2851, 3257, 3283, 3455, 0⟩,
  ⟨2, 4554, 3727, 0, 0, 3049, 0, 0, 0, 4386, 2556, 0, 0, 2664, 1899, 0, 652⟩,
  ⟨2, 0, 4226, 3622, 0, 3047, 0, 2619, 2451, 3219, 4119, 3620, 2019, 2440, 2116, 3187, 1933⟩,
  ⟨2, 3575, 3505, 0, 2953, 3179, 3411, 3781, 2044, 3812, 3724, 706, 2936, 3530, 3390, 3615, 1840⟩,
  ⟨1, 3573, 3998, 2502, 2253, 3467, 3568, 3042, 1052, 2236, 2317, 941, 1024, 2109, 2196, 2084, 766⟩,
  ⟨2, 3606, 3709, 0, 2394, 3136, 3356, 2956, 1624, 3466, 3350, 0, 2717, 3124, 1659, 2935, 450⟩,
  ⟨1, 4070, 3487, 1421, 2544, 3382, 3503, 3347, 3040, 4122, 3548, 284, 1001, 1821, 1956, 1930, 1122⟩,
  ⟨1, 4126, 3411, 3372, 0, 2949, 3123, 2977, 2970, 3741, 2620, 865, 143, 998, 1042, 1416, 488⟩,
  ⟨2, 3560, 3158, 2927, 2871, 3181, 0, 3698, 0, 3903, 3658, 1068, 2669, 3070, 2298, 3213, 1102⟩,
  ⟨2, 4143, 3726, 0, 0, 3555, 2950, 0, 0, 3950, 3350, 306, 1747, 3221, 2366, 2842, 1450⟩,
  ⟨2, 4174, 4483, 0, 2982, 3890, 3924, 3216, 2063, 3936, 4161, 479, 2768, 3837, 3872, 3184, 1064⟩,
  ⟨0, 3934, 3728, 0, 3130, 2418, 3273, 3597, 0, 3771, 3465, 0, 3161, 3754, 3690, 3640, 1722⟩,
  ⟨2, 4251, 3121, 2260, 2522, 3326, 3067, 3079, 2688, 4180, 3591, 518, 2609, 3488, 2325, 3039, 718⟩,
  ⟨2, 4101, 3207, 0, 3341, 3265, 3199, 3454, 0, 4034, 3614, 1284, 2115, 2174, 2845, 2410, 648⟩,
  ⟨2, 4114, 3635, 2643, 0, 3346, 0, 2903, 0, 3951, 3620, 2567, 1855, 3091, 2270, 2232, 952⟩,
  ⟨2, 3020, 3931, 3289, 0, 2350, 3302, 2833, 2411, 3166, 3792, 3199, 1151, 2640, 3361, 3154, 2252⟩,
  ⟨2, 3227, 2714, 0, 2651, 3015, 0, 3105, 3323, 3629, 3224, 217, 2138, 3137, 2270, 1400, 1323⟩,
  ⟨1, 3289, 4426, 0, 3030, 3708, 4015, 3005, 0, 3629, 4046, 0, 3013, 3667, 3706, 3231, 1621⟩,
  ⟨1, 3996, 3682, 2113, 2667, 3020, 3504, 3040, 2472, 3875, 3629, 718, 1822, 2517, 2682, 2775, 412⟩,
  ⟨2, 3612, 3890, 0, 0, 0, 3463, 0, 0, 3626, 3943, 292, 441, 2059, 3401, 1298, 0⟩,
  ⟨1, 3911, 3820, 1493, 3103, 2554, 2680, 2955, 0, 4016, 3706, 249, 2277, 2012, 2531, 492, 0⟩,
  ⟨2, 3819, 3788, 2371, 0, 3208, 3331, 3157, 1527, 4034, 3807, 790, 1432, 3168, 2882, 2879, 509⟩,
  ⟨1, 4197, 3563, 0, 3371, 2946, 2910, 3809, 0, 3744, 3624, 0, 3040, 982, 2152, 3858, 0⟩,
  ⟨2, 4120, 3369, 0, 3143, 3867, 3958, 3610, 0, 3948, 3636, 0, 3084, 3693, 3825, 3517, 0⟩,
  ⟨2, 4697, 3418, 2567, 2617, 3730, 2905, 3867, 2268, 4418, 3449, 940, 2732, 3623, 3153, 3551, 858⟩,
  ⟨2, 3966, 3612, 2488, 2807, 3306, 3052, 3588, 0, 3966, 3612, 2488, 2807, 3306, 3052, 3588, 0⟩,
  ⟨2, 3409, 4020, 2770, 3534, 3409, 0, 2790, 2845, 4016, 3969, 3010, 789, 1845, 2220, 2785, 2251⟩,
  ⟨2, 4321, 4034, 1999, 0, 0, 0, 0, 0, 4175, 4033, 1562, 1035, 2311, 2658, 3636, 905⟩,
  ⟨2, 4123, 3269, 0, 3121, 3544, 3668, 3870, 0, 3980, 3643, 430, 2917, 3415, 3677, 3855, 1888⟩,
  ⟨0, 3868, 3277, 0, 0, 3581, 4130, 4004, 0, 3881, 3533, 1974, 1822, 3641, 3927, 3550, 2044⟩,
  ⟨0, 3679, 3034, 0, 3108, 3882, 3834, 3201, 0, 3902, 2720, 0, 2461, 3591, 3713, 3272, 0⟩,
  ⟨1, 3883, 4003, 0, 1769, 2894, 3167, 3290, 0, 3973, 3804, 431, 354, 3343, 3566, 3254, 543⟩,
  ⟨0, 3890, 4091, 0, 0, 3744, 3870, 3352, 0, 3778, 4121, 599, 1540, 3590, 3945, 3399, 295⟩,
  ⟨2, 4158, 3670, 3271, 2406, 2764, 2749, 3011, 0, 4065, 3822, 1402, 2669, 3210, 2417, 3425, 0⟩,
  ⟨2, 4147, 3354, 0, 0, 3699, 3682, 3437, 0, 4072, 3768, 1268, 1236, 3317, 3444, 3513, 1581⟩,
  ⟨0, 3332, 3244, 0, 0, 0, 0, 0, 1991, 3530, 3435, 1102, 1304, 1539, 2229, 1465, 1892⟩,
  ⟨2, 4408, 3776, 0, 0, 0, 0, 0, 0, 3837, 3618, 1759, 1014, 1964, 2196, 2182, 1168⟩,
  ⟨0, 4173, 3462, 1638, 0, 2758, 2681, 2522, 0, 4063, 3539, 2112, 1264, 1416, 2125, 1420, 1375⟩,
  ⟨1, 4050, 3611, 3380, 2225, 3368, 3675, 3453, 2486, 3510, 3649, 1334, 2381, 3102, 2974, 3026, 1400⟩,
  ⟨2, 3950, 2682, 3039, 2271, 3877, 3780, 3549, 0, 3735, 3618, 766, 2026, 3436, 3772, 2978, 1064⟩,
  ⟨0, 3896, 3483, 0, 2929, 3106, 2983, 3484, 3065, 3962, 3603, 1159, 2970, 3543, 3410, 3471, 2764⟩,
  ⟨0, 3826, 3825, 0, 2588, 3529, 3464, 3833, 2335, 4024, 3699, 864, 2155, 3576, 3366, 3485, 904⟩,
  ⟨0, 3689, 2999, 0, 3616, 3837, 4217, 3371, 2423, 2972, 3276, 252, 3449, 3900, 4231, 3454, 662⟩,
  ⟨1, 3997, 3557, 0, 2623, 3480, 3887, 3435, 2173, 3916, 3749, 512, 2700, 3406, 3750, 3486, 943⟩,
  ⟨2, 3845, 3766, 2532, 2230, 3614, 2996, 2270, 0, 3870, 3241, 1896, 1627, 3668, 3132, 3087, 1591⟩,
  ⟨2, 4328, 3643, 2131, 2436, 3404, 3719, 2616, 0, 4015, 3820, 1850, 985, 2611, 2731, 2085, 278⟩,
  ⟨2, 3756, 3882, 0, 2925, 3255, 3179, 3800, 0, 3977, 3537, 298, 2520, 3546, 3582, 3648, 303⟩,
  ⟨2, 3528, 3357, 0, 2573, 3551, 3588, 3155, 0, 3665, 3447, 0, 1751, 3532, 3194, 3221, 518⟩,
  ⟨1, 4098, 4291, 1054, 2733, 2318, 3323, 3360, 0, 4095, 4045, 1445, 2122, 2687, 3073, 3066, 757⟩,
  ⟨2, 4207, 3373, 2438, 2258, 3166, 3145, 3151, 2273, 3931, 3494, 764, 2161, 3616, 3729, 3552, 1272⟩,
  ⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 3711, 3692, 2638, 664, 2222, 2594, 1834, 577⟩,
  ⟨1, 4088, 3940, 0, 0, 3404, 3273, 2222, 0, 3860, 3546, 609, 1834, 3101, 3483, 2969, 910⟩,
  ⟨1, 3688, 3545, 0, 0, 3433, 2939, 3047, 0, 3785, 3945, 567, 1793, 3546, 3407, 3180, 0⟩,
  ⟨2, 3827, 3172, 2018, 2857, 3421, 3034, 3367, 2329, 3928, 3384, 1146, 2832, 3328, 3316, 3697, 1299⟩,
  ⟨1, 3986, 2199, 0, 2745, 3727, 3480, 3620, 0, 3909, 3458, 176, 2398, 3458, 3501, 3446, 395⟩,
  ⟨0, 3916, 3503, 2565, 2667, 3656, 3570, 3554, 2635, 3905, 3729, 1545, 2844, 3585, 3587, 3309, 1274⟩,
  ⟨2, 4203, 3519, 0, 0, 0, 0, 3880, 0, 4019, 3300, 1603, 2715, 2584, 2618, 3904, 0⟩,
  ⟨2, 3866, 4117, 0, 0, 2833, 3794, 2967, 0, 3781, 3448, 0, 0, 3274, 3894, 3427, 0⟩,
  ⟨2, 4201, 3933, 0, 2608, 3467, 2942, 3125, 0, 4201, 3933, 0, 2608, 3467, 2942, 3125, 0⟩,
  ⟨2, 3773, 3131, 0, 3219, 3734, 4044, 3409, 0, 3807, 3360, 0, 2445, 3857, 3958, 3481, 688⟩,
  ⟨1, 4241, 3673, 0, 2962, 3328, 2886, 0, 0, 4676, 1836, 0, 1481, 1664, 1443, 0, 0⟩,
  ⟨2, 4011, 3693, 1657, 2941, 3565, 3599, 3364, 0, 3912, 3558, 1190, 1891, 3555, 3503, 3541, 935⟩,
  ⟨2, 3811, 3476, 0, 0, 3529, 3625, 3397, 0, 3671, 3757, 1358, 1587, 1598, 3562, 3613, 0⟩,
  ⟨2, 4107, 4148, 3496, 0, 3047, 3065, 3165, 0, 3905, 4083, 2323, 0, 3061, 1623, 3456, 0⟩,
  ⟨0, 3907, 3713, 0, 3042, 3022, 3177, 3561, 0, 3795, 3466, 0, 2877, 3252, 2764, 3717, 1093⟩,
  ⟨0, 3742, 2990, 0, 2712, 3629, 3401, 3295, 2216, 3884, 3325, 1205, 2504, 3129, 3162, 2749, 2027⟩,
  ⟨0, 4200, 3271, 0, 2917, 3693, 2930, 3453, 2698, 4003, 3465, 626, 2828, 3844, 3321, 3295, 2121⟩,
  ⟨0, 4106, 3806, 0, 3104, 3542, 3939, 3615, 0, 3801, 3788, 150, 3106, 3503, 3918, 3546, 0⟩,
  ⟨0, 3758, 3222, 0, 3221, 3607, 3611, 3619, 1827, 3883, 3630, 0, 2706, 3428, 3433, 3510, 1456⟩,
  ⟨0, 3965, 3857, 2844, 3245, 3859, 3907, 3792, 3119, 3892, 3858, 2092, 3314, 3984, 3962, 3508, 1974⟩,
  ⟨0, 0, 0, 0, 3754, 0, 0, 4182, 0, 3120, 3053, 345, 2795, 3344, 2421, 3172, 463⟩,
  ⟨1, 3967, 3380, 2977, 2216, 3710, 3325, 3536, 2436, 3912, 3633, 2276, 1763, 3502, 3091, 2155, 826⟩,
  ⟨2, 3920, 3693, 0, 3272, 3602, 3927, 3621, 0, 3981, 3606, 206, 2903, 3559, 3217, 2892, 675⟩,
  ⟨1, 3969, 4170, 3341, 0, 2295, 3188, 3430, 0, 3697, 4313, 2001, 493, 2098, 2884, 1224, 907⟩,
  ⟨1, 3824, 4029, 0, 2946, 3180, 3505, 3508, 0, 3969, 3936, 0, 2552, 2978, 3325, 3540, 307⟩,
  ⟨0, 3929, 0, 0, 3551, 3874, 3588, 3504, 2693, 3825, 3366, 230, 2914, 3724, 3540, 3680, 1650⟩,
  ⟨0, 3779, 3299, 0, 3027, 3543, 3253, 3779, 3152, 3731, 3490, 0, 2981, 3487, 3396, 3745, 3048⟩,
  ⟨0, 4015, 3449, 0, 3283, 3481, 3778, 3699, 0, 3931, 3326, 840, 3153, 3532, 3799, 3602, 274⟩,
  ⟨0, 3927, 3450, 0, 3540, 4039, 3873, 3496, 2605, 3656, 3444, 242, 3177, 3967, 3998, 3428, 1236⟩,
  ⟨1, 3988, 3795, 2919, 1661, 3112, 2872, 3181, 2199, 4243, 3969, 1539, 920, 2666, 2372, 1942, 1179⟩,
  ⟨0, 3930, 3445, 0, 2758, 3447, 3565, 3791, 0, 3848, 3935, 650, 2916, 3550, 3618, 3694, 869⟩,
  ⟨2, 4210, 3548, 0, 3168, 2991, 0, 3898, 0, 3936, 3734, 270, 2653, 2613, 2004, 3823, 939⟩,
  ⟨0, 3366, 3759, 0, 3054, 3483, 3379, 3553, 0, 3868, 3731, 726, 2391, 3489, 3327, 3514, 1063⟩,
  ⟨1, 3778, 3865, 0, 3219, 3581, 3896, 3635, 2966, 3856, 3795, 473, 3055, 3686, 3693, 3686, 2022⟩,
  ⟨2, 3826, 4234, 0, 2514, 3555, 3841, 3572, 2288, 3718, 4027, 0, 3020, 3318, 3309, 3610, 254⟩,
  ⟨2, 3678, 4086, 0, 0, 0, 0, 0, 0, 3842, 3946, 0, 1028, 2903, 2451, 3202, 662⟩,
  ⟨2, 4012, 3641, 2978, 3173, 3530, 3762, 3691, 3498, 3997, 3988, 695, 2730, 3306, 3517, 3412, 1533⟩,
  ⟨1, 4112, 3797, 0, 2552, 2918, 3138, 1605, 2002, 3930, 3738, 793, 2151, 3210, 3058, 1719, 1102⟩,
  ⟨1, 4135, 3787, 0, 0, 0, 3683, 3309, 0, 4110, 3678, 1597, 0, 507, 1030, 3198, 1668⟩,
  ⟨0, 3924, 3813, 2880, 2860, 3431, 3485, 3309, 3050, 3715, 3921, 1440, 2964, 3394, 3591, 3564, 2915⟩,
  ⟨2, 3585, 3589, 1623, 2743, 3512, 3433, 3494, 2369, 3799, 3695, 619, 2225, 3534, 3665, 3511, 1574⟩,
  ⟨0, 3409, 3502, 0, 2874, 3729, 3410, 3262, 2055, 3439, 3126, 0, 2854, 3662, 3449, 3246, 1381⟩,
  ⟨0, 4011, 3837, 2788, 0, 3275, 3478, 3558, 2562, 3699, 4288, 1483, 1432, 2408, 2815, 2025, 1256⟩,
  ⟨2, 4103, 3563, 3355, 1987, 2333, 3372, 2448, 2676, 3875, 3617, 3188, 1042, 1200, 1605, 1456, 2831⟩,
  ⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 3408, 2712, 2857, 955, 2111, 2325, 2224, 1289⟩,
  ⟨2, 4162, 3226, 0, 3192, 3758, 3759, 3826, 0, 4160, 3716, 1516, 3134, 3408, 3811, 3840, 733⟩,
  ⟨1, 3993, 4144, 0, 0, 3190, 3386, 0, 0, 3301, 3434, 0, 876, 2272, 2837, 1154, 431⟩,
  ⟨2, 3996, 4095, 3141, 0, 3312, 0, 3907, 0, 4049, 3844, 1691, 2505, 3475, 3225, 3499, 1475⟩,
  ⟨1, 4266, 3937, 2019, 2923, 3645, 3558, 3809, 1939, 4095, 3852, 1282, 2428, 2970, 3417, 2644, 781⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : SubjectMTX -> Bool) (f : SubjectMTX -> Int) : List Int :=
  (subjects.filter pred).map f

def isCD  (s : SubjectMTX) : Bool := s.grp == 2
def isNI  (s : SubjectMTX) : Bool := s.grp == 0
def isIBD (s : SubjectMTX) : Bool := s.grp == 2 || s.grp == 1

/-- Equal-weight RKR-MTX8 microbial RNA pathway balance (zero fitted weights) -/
def rkrMtx8Base (s : SubjectMTX) : Int :=
  s.b_p1 + s.b_p2 + s.b_p3 - s.b_n1 - s.b_n2 - s.b_n3 - s.b_n4 - s.b_n5

def rkrMtx8Mean (s : SubjectMTX) : Int :=
  s.m_p1 + s.m_p2 + s.m_p3 - s.m_n1 - s.m_n2 - s.m_n3 - s.m_n4 - s.m_n5

theorem cohort_counts :
    subjects.length = 104 ∧
    (subjects.filter isCD).length = 50 ∧
    (subjects.filter isIBD).length = 78 ∧
    (subjects.filter isNI).length = 26 := by
  decide

theorem base_cd_sweep :
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) = 2072 ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => -s.b_n1)) (scoresWhere isNI (fun s => -s.b_n1)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => -s.b_n2)) (scoresWhere isNI (fun s => -s.b_n2)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => -s.b_n3)) (scoresWhere isNI (fun s => -s.b_n3)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => -s.b_n4)) (scoresWhere isNI (fun s => -s.b_n4)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => -s.b_n5)) (scoresWhere isNI (fun s => -s.b_n5)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => s.b_p1)) (scoresWhere isNI (fun s => s.b_p1)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => s.b_p2)) (scoresWhere isNI (fun s => s.b_p2)) ∧
    mw2 (scoresWhere isCD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isCD (fun s => s.b_p3)) (scoresWhere isNI (fun s => s.b_p3)) := by
  decide

theorem base_ibd_sweep :
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) = 3204 ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => -s.b_n1)) (scoresWhere isNI (fun s => -s.b_n1)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => -s.b_n2)) (scoresWhere isNI (fun s => -s.b_n2)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => -s.b_n3)) (scoresWhere isNI (fun s => -s.b_n3)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => -s.b_n4)) (scoresWhere isNI (fun s => -s.b_n4)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => -s.b_n5)) (scoresWhere isNI (fun s => -s.b_n5)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => s.b_p1)) (scoresWhere isNI (fun s => s.b_p1)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => s.b_p2)) (scoresWhere isNI (fun s => s.b_p2)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Base) (scoresWhere isNI rkrMtx8Base) > mw2 (scoresWhere isIBD (fun s => s.b_p3)) (scoresWhere isNI (fun s => s.b_p3)) := by
  decide

theorem mean_cd_sweep :
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) = 2099 ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => -s.m_n1)) (scoresWhere isNI (fun s => -s.m_n1)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => -s.m_n2)) (scoresWhere isNI (fun s => -s.m_n2)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => -s.m_n3)) (scoresWhere isNI (fun s => -s.m_n3)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => -s.m_n4)) (scoresWhere isNI (fun s => -s.m_n4)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => -s.m_n5)) (scoresWhere isNI (fun s => -s.m_n5)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => s.m_p1)) (scoresWhere isNI (fun s => s.m_p1)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => s.m_p2)) (scoresWhere isNI (fun s => s.m_p2)) ∧
    mw2 (scoresWhere isCD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isCD (fun s => s.m_p3)) (scoresWhere isNI (fun s => s.m_p3)) := by
  decide

theorem mean_ibd_sweep :
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) = 3319 ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_n1)) (scoresWhere isNI (fun s => -s.m_n1)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_n2)) (scoresWhere isNI (fun s => -s.m_n2)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_n3)) (scoresWhere isNI (fun s => -s.m_n3)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_n4)) (scoresWhere isNI (fun s => -s.m_n4)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => -s.m_n5)) (scoresWhere isNI (fun s => -s.m_n5)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => s.m_p1)) (scoresWhere isNI (fun s => s.m_p1)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => s.m_p2)) (scoresWhere isNI (fun s => s.m_p2)) ∧
    mw2 (scoresWhere isIBD rkrMtx8Mean) (scoresWhere isNI rkrMtx8Mean) > mw2 (scoresWhere isIBD (fun s => s.m_p3)) (scoresWhere isNI (fun s => s.m_p3)) := by
  decide


end RKRCrohnsMetatranscriptomics

-- ============================================================================
-- MODULE 16_4Omic_Stool_SuperFusion
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: 4-Way Non-Invasive Stool Super-Fusion (LC-MS Metabolomics + Microbial RNA + Proteomics + Fecal Calprotectin)
  Dataset: HMP2 / IBDMDB (Lloyd-Price et al., Nature 2019; 82 matched human subjects across all 4 stool modalities)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohns4OmicSuperFusion

/--
  One matched human subject from HMP2/IBDMDB (82 subjects: 36 CD, 23 UC, 23 non-IBD).
  mbx  = frozen RKR-MBX7 LC-MS metabolomics score
  mtx  = frozen RKR-MTX8 microbial RNA metatranscriptomics score
  prot = frozen RKR-PROT9 stool metaproteomics score
  fcal = clinical Fecal Calprotectin round(1000 * log10(1 + ug/g))
-/
structure Subject4Omic where
  grp    : Nat
  b_mbx  : Int
  b_mtx  : Int
  b_prot : Int
  b_fcal : Int
  m_mbx  : Int
  m_mtx  : Int
  m_prot : Int
  m_fcal : Int

def subjects : List Subject4Omic := [
  ⟨2, 17038, 1630, 135, 2290, 16263, -1823, 851, 1863⟩,
  ⟨2, 27153, 6476, 2100, 2256, 22152, 6633, 2479, 1632⟩,
  ⟨1, 22951, -2964, -1225, 1171, 21435, -3688, -1434, 1177⟩,
  ⟨1, 16754, -6214, 2886, 1023, 20007, -4449, 1228, 1227⟩,
  ⟨1, 16109, -257, 1021, 2377, 19170, -3151, 1588, 2297⟩,
  ⟨1, 23769, -2733, 58, 714, 22125, -3524, -494, 1294⟩,
  ⟨2, 25313, 5232, 1635, 2183, 20088, 1727, 1555, 1850⟩,
  ⟨2, 24896, -269, 1748, 2061, 27301, -737, 1666, 1434⟩,
  ⟨2, 19684, -8288, 778, 1934, 17119, -7069, -989, 1405⟩,
  ⟨1, 22995, -3309, -1099, 1253, 20783, -2685, -2590, 1756⟩,
  ⟨2, 17491, -6151, 688, 1345, 16327, -4069, -543, 1267⟩,
  ⟨1, 23153, -6838, -1681, 2289, 23630, 124, -1187, 2143⟩,
  ⟨1, 18558, -1110, 699, 1505, 16604, 3139, -277, 1173⟩,
  ⟨2, 21620, -105, -2163, 2268, 26088, -3723, -522, 2440⟩,
  ⟨2, 24480, 1364, 1584, 1179, 23483, -4020, -291, 1134⟩,
  ⟨0, 13243, -4756, -346, 1221, 15169, -8731, -1078, 1254⟩,
  ⟨2, 17155, -5050, -394, 1310, 19752, -3890, 424, 1318⟩,
  ⟨2, 17131, -5951, -1623, 1943, 20709, -1260, -213, 1501⟩,
  ⟨2, 30029, -656, 1748, 1738, 30818, -2401, 2642, 2104⟩,
  ⟨1, 13976, -6043, -1582, 2536, 12731, -7563, -2024, 1640⟩,
  ⟨1, 25963, -4912, 2438, 1329, 23483, -1986, 1970, 1371⟩,
  ⟨1, 28507, -5276, 301, 2415, 23471, -2664, 102, 2182⟩,
  ⟨2, 25967, -7089, 537, 1653, 18905, -6535, -1106, 1338⟩,
  ⟨2, 15933, -4705, 352, 2355, 19971, -5110, -916, 1747⟩,
  ⟨2, 26011, -2687, 3209, 2401, 25509, -2687, 1175, 2398⟩,
  ⟨2, 26183, -2379, 1185, 2380, 21044, 1105, 1563, 1963⟩,
  ⟨2, 31373, 10354, 2225, 2371, 24526, -775, 126, 2256⟩,
  ⟨2, 26837, -6811, 2234, 2306, 21232, -7699, 83, 2366⟩,
  ⟨0, 13925, -4570, -263, 2167, 12492, -5596, -1028, 1968⟩,
  ⟨0, 16869, -7312, -1924, 2056, 19687, -6415, -1237, 1349⟩,
  ⟨1, 24641, -3234, 699, 2371, 25446, -2852, 99, 1941⟩,
  ⟨0, 14400, -2985, -551, 2308, 13846, -4271, -1056, 1255⟩,
  ⟨2, 21666, 169, 275, 2277, 23880, -2432, -748, 2331⟩,
  ⟨2, 26116, -3317, 1097, 2479, 28508, -3983, 226, 2461⟩,
  ⟨0, 16447, 4585, -263, 1185, 20256, -362, -335, 1383⟩,
  ⟨0, 27575, 1312, 0, 1517, 23259, 2114, 329, 1411⟩,
  ⟨1, 26809, -4166, -1760, 1919, 25282, -4390, -1149, 2238⟩,
  ⟨0, 15431, -8188, 445, 1627, 15633, -7434, -715, 1445⟩,
  ⟨0, 16976, -8098, -406, 1576, 18563, -4899, -988, 1734⟩,
  ⟨0, 12975, -10776, -1213, 2128, 14066, -9196, -346, 1664⟩,
  ⟨1, 17430, -8044, -1903, 2454, 20555, -6108, 891, 1865⟩,
  ⟨2, 25644, -967, -1002, 2545, 20463, -4098, -28, 2569⟩,
  ⟨2, 21187, -5521, -176, 2438, 15728, -5787, -1919, 1349⟩,
  ⟨2, 22206, -5982, -2808, 1412, 17263, -5104, -1043, 1302⟩,
  ⟨1, 27519, -2291, -125, 2441, 27800, -2120, 1131, 2519⟩,
  ⟨1, 24982, -2186, 497, 2505, 25204, -3629, 1290, 2554⟩,
  ⟨1, 24787, -7387, -110, 2525, 20953, -5655, -958, 2549⟩,
  ⟨0, 22188, -6098, 564, 1369, 17293, -5420, -527, 1251⟩,
  ⟨2, 25458, 3842, -1577, 2505, 25731, -2899, -99, 2367⟩,
  ⟨2, 24907, -1611, 176, 2346, 23708, -3366, 739, 2312⟩,
  ⟨2, 16868, -4008, 87, 2008, 17636, -4008, -1290, 1639⟩,
  ⟨2, 13046, -7502, -1552, 2394, 17652, -7262, -1140, 1862⟩,
  ⟨1, 31727, -1262, 1301, 2352, 26863, 1924, -362, 2095⟩,
  ⟨2, 16328, -4108, -1479, 2292, 18252, -4765, -1020, 1419⟩,
  ⟨2, 25306, -3264, 97, 2187, 18897, -1574, -133, 2065⟩,
  ⟨2, 28182, 2474, 3592, 1908, 25601, 2171, 1811, 1292⟩,
  ⟨0, 19407, -5182, -1829, 2312, 17652, -6442, -2386, 1391⟩,
  ⟨0, 17191, -8521, 1066, 2251, 18779, -5157, 1384, 1581⟩,
  ⟨0, 12830, -8220, -2045, 1124, 13793, -7315, -2905, 1168⟩,
  ⟨0, 9952, -6288, -5029, 1243, 10835, -6334, -3956, 1263⟩,
  ⟨0, 14442, -7256, -1600, 1436, 12408, -6900, -1810, 1576⟩,
  ⟨0, 11036, -7936, -3123, 1494, 12039, -5677, -1705, 1313⟩,
  ⟨1, 12446, -4899, -2404, 2492, 15635, -1516, -1227, 2471⟩,
  ⟨2, 24837, -6809, 699, 2455, 19065, -5453, 504, 1736⟩,
  ⟨1, 26169, 2567, 2748, 2450, 23216, 2405, 537, 2090⟩,
  ⟨0, 21862, -13281, -1314, 1452, 16322, -8087, -41, 1639⟩,
  ⟨0, 21256, -9676, -1301, 1197, 14332, -9436, -703, 1232⟩,
  ⟨0, 14876, -10176, -3266, 1142, 14128, -8464, -1549, 1179⟩,
  ⟨0, 15420, -6186, -4294, 1172, 11984, -6214, -2349, 1198⟩,
  ⟨2, 23781, -2299, 643, 2090, 19530, -4092, -366, 2352⟩,
  ⟨1, 12784, -9654, -3674, 1340, 13717, -8018, -3674, 1496⟩,
  ⟨2, 24500, -7710, 1280, 2544, 20565, -5766, -921, 2306⟩,
  ⟨2, 24509, 7764, 1079, 2444, 23187, -2458, 657, 1800⟩,
  ⟨2, 25231, -7023, -865, 2345, 24206, -5818, -554, 2261⟩,
  ⟨1, 28179, -4306, 374, 2341, 27080, -2779, -614, 2137⟩,
  ⟨1, 26644, 930, -539, 1841, 23286, 2982, -942, 1614⟩,
  ⟨0, 14776, -5518, -2946, 1177, 12969, -7352, -3253, 1189⟩,
  ⟨2, 15208, -6754, -1752, 2386, 16407, -6396, 491, 2195⟩,
  ⟨0, 14167, -8419, -3806, 1161, 13694, -8027, -2894, 1183⟩,
  ⟨0, 24406, -2237, -21, 1908, 19730, -466, -669, 1298⟩,
  ⟨2, 28555, -1795, 3076, 2121, 27223, 2546, 2307, 2409⟩,
  ⟨1, 17211, 1561, 845, 1536, 18234, -835, -313, 1531⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def rank2Of (v : Int) (all : List Int) : Int :=
  all.foldl (fun acc u => if v > u then acc + 2 else if v == u then acc + 1 else acc) 0

def ranks2 (vals : List Int) : List Int :=
  vals.map (fun v => rank2Of v vals)

def zipAdd3 (a b c : List Int) : List Int :=
  ((a.zip b).zip c).map (fun ((x, y), z) => x + y + z)

def zipAdd4 (a b c d : List Int) : List Int :=
  (((a.zip b).zip c).zip d).map (fun (((x, y), z), w) => x + y + z + w)

def isCD  (s : Subject4Omic) : Bool := s.grp == 2
def isNI  (s : Subject4Omic) : Bool := s.grp == 0
def isIBD (s : Subject4Omic) : Bool := s.grp == 2 || s.grp == 1

def filterScores (pred : Subject4Omic -> Bool) (scores : List Int) : List Int :=
  ((subjects.zip scores).filter (fun (s, _) => pred s)).map (fun (_, v) => v)

def bMbx  : List Int := subjects.map (fun s => s.b_mbx)
def bMtx  : List Int := subjects.map (fun s => s.b_mtx)
def bProt : List Int := subjects.map (fun s => s.b_prot)
def bFcal : List Int := subjects.map (fun s => s.b_fcal)

def mMbx  : List Int := subjects.map (fun s => s.m_mbx)
def mMtx  : List Int := subjects.map (fun s => s.m_mtx)
def mProt : List Int := subjects.map (fun s => s.m_prot)
def mFcal : List Int := subjects.map (fun s => s.m_fcal)

def super3Base : List Int := zipAdd3 (ranks2 bMbx) (ranks2 bMtx) (ranks2 bFcal)
def super3Mean : List Int := zipAdd3 (ranks2 mMbx) (ranks2 mMtx) (ranks2 mFcal)
def super4Base : List Int := zipAdd4 (ranks2 bMbx) (ranks2 bMtx) (ranks2 bProt) (ranks2 bFcal)
def super4Mean : List Int := zipAdd4 (ranks2 mMbx) (ranks2 mMtx) (ranks2 mProt) (ranks2 mFcal)

def aucCD  (scores : List Int) : Nat := mw2 (filterScores isCD scores)  (filterScores isNI scores)
def aucIBD (scores : List Int) : Nat := mw2 (filterScores isIBD scores) (filterScores isNI scores)

theorem cohort_counts :
    subjects.length = 82 ∧
    (subjects.filter isCD).length = 36 ∧
    (subjects.filter isIBD).length = 59 ∧
    (subjects.filter isNI).length = 23 := by
  decide

theorem super3_strict_sweep :
    aucCD super3Base = 1499 ∧
    aucIBD super3Base = 2403 ∧
    aucCD super3Mean = 1492 ∧
    aucIBD super3Mean = 2443 ∧
    aucCD super3Base > aucCD bMbx ∧ aucCD super3Base > aucCD bFcal ∧ aucCD super3Base > aucCD bProt ∧ aucCD super3Base > aucCD bMtx ∧
    aucIBD super3Base > aucIBD bMbx ∧ aucIBD super3Base > aucIBD bFcal ∧ aucIBD super3Base > aucIBD bProt ∧ aucIBD super3Base > aucIBD bMtx ∧
    aucCD super3Mean > aucCD mMbx ∧ aucCD super3Mean > aucCD mFcal ∧ aucCD super3Mean > aucCD mProt ∧ aucCD super3Mean > aucCD mMtx ∧
    aucIBD super3Mean > aucIBD mMbx ∧ aucIBD super3Mean > aucIBD mFcal ∧ aucIBD super3Mean > aucIBD mProt ∧ aucIBD super3Mean > aucIBD mMtx := by
  decide

theorem super4_strict_sweep :
    aucCD super4Base = 1499 ∧
    aucIBD super4Base = 2383 ∧
    aucCD super4Mean = 1471 ∧
    aucIBD super4Mean = 2406 ∧
    aucCD super4Base > aucCD bMbx ∧ aucCD super4Base > aucCD bFcal ∧ aucCD super4Base > aucCD bProt ∧ aucCD super4Base > aucCD bMtx ∧
    aucIBD super4Base > aucIBD bMbx ∧ aucIBD super4Base > aucIBD bFcal ∧ aucIBD super4Base > aucIBD bProt ∧ aucIBD super4Base > aucIBD bMtx ∧
    aucCD super4Mean > aucCD mMbx ∧ aucCD super4Mean > aucCD mFcal ∧ aucCD super4Mean > aucCD mProt ∧ aucCD super4Mean > aucCD mMtx ∧
    aucIBD super4Mean > aucIBD mMbx ∧ aucIBD super4Mean > aucIBD mFcal ∧ aucIBD super4Mean > aucIBD mProt ∧ aucIBD super4Mean > aucIBD mMtx := by
  decide


end RKRCrohns4OmicSuperFusion

-- ============================================================================
-- MODULE 17_Blood_DNA_Methylation
-- ============================================================================

/-
  RKR Networks LLP — Formal Lean 4 Verification Pack
  Target: Human Peripheral Blood DNA Methylation (Epigenetics, 450K CpG Beta-Values) in Crohn's Disease & IBD
  Dataset: GSE32148 (Harris et al., IBD 2012; 48 human blood methylomes: 17 CD, 11 UC, 20 Normal, GPL13534)
  Author: Ravipati Ajay Kumar, RKR Networks LLP
  License: MIT
  Lean Version: 4.33.1 (no Mathlib, no sorry, no native_decide, zero axioms)
-/


namespace RKRCrohnsBloodMethylation

/--
  One human peripheral blood DNA methylation profile from GSE32148 (Illumina 450K, round(10000 * beta)).
  grp: 2 = Crohn's Disease (17), 1 = Ulcerative Colitis (11), 0 = Normal Control (20).
  CpGs: vmp1 (cg16936953), rps6 (cg17501210), sbno2 (cg18608055), bcl3 (cg26470501),
        tnfsf (cg01059398), itgb2 (cg16176675), vmp1b (cg12054453), socs3 (cg18181703).
-/
structure BloodMethylome where
  grp   : Nat
  vmp1  : Int
  rps6  : Int
  sbno2 : Int
  bcl3  : Int
  tnfsf : Int
  itgb2 : Int
  vmp1b : Int
  socs3 : Int

def samples : List BloodMethylome := [
  ⟨2, 4633, 6169, 5585, 5074, 4625, 7811, 2680, 4299⟩,
  ⟨0, 4562, 5672, 5463, 4456, 4529, 8028, 2604, 3862⟩,
  ⟨0, 4775, 6557, 5626, 5603, 4662, 7945, 3096, 4571⟩,
  ⟨2, 4570, 6599, 5819, 5265, 4025, 7405, 2643, 4812⟩,
  ⟨2, 4091, 7117, 5614, 5160, 4465, 8017, 2038, 4962⟩,
  ⟨0, 4024, 7490, 5453, 5228, 4132, 8035, 2040, 5072⟩,
  ⟨0, 4215, 7653, 4764, 5419, 4310, 8315, 1938, 4387⟩,
  ⟨0, 4857, 7127, 6426, 5241, 4573, 7867, 2879, 4899⟩,
  ⟨0, 5160, 7461, 5491, 5206, 4438, 7964, 3109, 4867⟩,
  ⟨0, 5542, 6680, 6068, 5099, 4344, 7942, 3339, 4960⟩,
  ⟨0, 4555, 6738, 6020, 5042, 4037, 7932, 2428, 4512⟩,
  ⟨0, 4975, 7833, 5534, 5592, 4987, 7919, 2930, 4986⟩,
  ⟨0, 4712, 7119, 5259, 5210, 4123, 7766, 2614, 4802⟩,
  ⟨0, 4735, 7312, 5637, 5300, 4539, 8192, 2872, 4578⟩,
  ⟨0, 3905, 7489, 3594, 5720, 3601, 7150, 2199, 4830⟩,
  ⟨0, 4600, 7780, 4105, 5812, 4291, 7578, 3048, 4909⟩,
  ⟨0, 3955, 8126, 3642, 5761, 4671, 7845, 2535, 4541⟩,
  ⟨0, 4867, 7875, 4439, 5870, 4652, 7609, 3060, 4779⟩,
  ⟨0, 4000, 7666, 3980, 5998, 3436, 7115, 2119, 4272⟩,
  ⟨0, 3154, 7662, 3636, 5329, 3917, 7177, 1659, 4214⟩,
  ⟨2, 4610, 6967, 3754, 5823, 4239, 7662, 2875, 4643⟩,
  ⟨2, 3022, 5650, 2693, 5163, 3261, 6449, 1841, 3697⟩,
  ⟨2, 4762, 7431, 4334, 5788, 4379, 7658, 3347, 4755⟩,
  ⟨2, 4567, 6960, 5023, 5907, 4490, 7347, 3033, 4713⟩,
  ⟨2, 3237, 7059, 2034, 4960, 3523, 7455, 1520, 3416⟩,
  ⟨2, 2570, 6638, 2706, 5376, 2959, 7531, 1204, 4153⟩,
  ⟨2, 2920, 6680, 3101, 4469, 3786, 7646, 1442, 3910⟩,
  ⟨2, 4176, 7555, 4406, 5880, 3824, 6958, 2509, 4546⟩,
  ⟨2, 2176, 6023, 2927, 4657, 4553, 7199, 1300, 3448⟩,
  ⟨2, 2846, 6981, 3669, 4965, 4860, 6816, 1575, 4052⟩,
  ⟨2, 3522, 5871, 4573, 4324, 3935, 8130, 1445, 4090⟩,
  ⟨2, 2375, 5541, 4649, 4639, 3707, 6661, 1239, 4662⟩,
  ⟨2, 3427, 6672, 5334, 5238, 3442, 5704, 1677, 4793⟩,
  ⟨2, 3104, 6465, 4113, 4241, 4404, 8083, 1494, 3356⟩,
  ⟨1, 6192, 7359, 6227, 5553, 5028, 8093, 4004, 5405⟩,
  ⟨0, 5930, 7521, 5992, 5412, 4875, 8036, 4268, 5302⟩,
  ⟨0, 4450, 6530, 5442, 4802, 4065, 7732, 2223, 4953⟩,
  ⟨1, 4044, 6585, 5478, 4740, 3934, 7645, 2195, 4734⟩,
  ⟨1, 5566, 7119, 5704, 5277, 4327, 8267, 3498, 4566⟩,
  ⟨0, 4866, 6900, 5754, 5258, 4051, 7907, 3090, 4519⟩,
  ⟨1, 4054, 7535, 4758, 5222, 4442, 7506, 2770, 4601⟩,
  ⟨1, 3811, 7079, 4070, 5652, 3880, 7450, 2505, 4533⟩,
  ⟨1, 2605, 6156, 3917, 4416, 3440, 5921, 1316, 4408⟩,
  ⟨1, 4016, 7490, 4041, 5533, 4070, 7274, 2752, 4927⟩,
  ⟨1, 3962, 5594, 4302, 4968, 4645, 6913, 2576, 4232⟩,
  ⟨1, 3967, 6844, 3893, 5825, 3606, 7151, 2266, 4902⟩,
  ⟨1, 4205, 7412, 4440, 5802, 4002, 7335, 2649, 4731⟩,
  ⟨1, 2667, 5974, 4232, 4626, 3358, 7261, 1075, 3676⟩
]

def mw2Pair (p : Int) (negs : List Int) : Nat :=
  negs.foldl (fun acc n => if p > n then acc + 2 else if p == n then acc + 1 else acc) 0

def mw2 (poss negs : List Int) : Nat :=
  poss.foldl (fun acc p => acc + mw2Pair p negs) 0

def scoresWhere (pred : BloodMethylome -> Bool) (f : BloodMethylome -> Int) : List Int :=
  (samples.filter pred).map f

def isCD   (s : BloodMethylome) : Bool := s.grp == 2
def isUC   (s : BloodMethylome) : Bool := s.grp == 1
def isIBD  (s : BloodMethylome) : Bool := s.grp == 2 || s.grp == 1
def isNorm (s : BloodMethylome) : Bool := s.grp == 0

/-- Equal-weight RKR-EPI6b 6-locus hypomethylation sum (zero fitted weights) -/
def rkrEpi6b (s : BloodMethylome) : Int :=
  -(s.vmp1 + s.rps6 + s.sbno2 + s.bcl3 + s.tnfsf + s.itgb2)

theorem cohort_counts :
    samples.length = 48 ∧
    (samples.filter isCD).length = 17 ∧
    (samples.filter isUC).length = 11 ∧
    (samples.filter isNorm).length = 20 := by
  decide

theorem task1_cd_vs_normal_epigenetic_sweep :
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) = 588 ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.vmp1)) (scoresWhere isNorm (fun s => -s.vmp1)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.rps6)) (scoresWhere isNorm (fun s => -s.rps6)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.itgb2)) (scoresWhere isNorm (fun s => -s.itgb2)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.vmp1b)) (scoresWhere isNorm (fun s => -s.vmp1b)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.sbno2)) (scoresWhere isNorm (fun s => -s.sbno2)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.socs3)) (scoresWhere isNorm (fun s => -s.socs3)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.tnfsf)) (scoresWhere isNorm (fun s => -s.tnfsf)) ∧
    mw2 (scoresWhere isCD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isCD (fun s => -s.bcl3)) (scoresWhere isNorm (fun s => -s.bcl3)) := by
  decide

theorem task2_ibd_vs_normal_epigenetic_sweep :
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) = 914 ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.vmp1)) (scoresWhere isNorm (fun s => -s.vmp1)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.rps6)) (scoresWhere isNorm (fun s => -s.rps6)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.itgb2)) (scoresWhere isNorm (fun s => -s.itgb2)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.vmp1b)) (scoresWhere isNorm (fun s => -s.vmp1b)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.sbno2)) (scoresWhere isNorm (fun s => -s.sbno2)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.socs3)) (scoresWhere isNorm (fun s => -s.socs3)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.tnfsf)) (scoresWhere isNorm (fun s => -s.tnfsf)) ∧
    mw2 (scoresWhere isIBD rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isIBD (fun s => -s.bcl3)) (scoresWhere isNorm (fun s => -s.bcl3)) := by
  decide

theorem task3_uc_vs_normal_epigenetic_sweep :
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) = 326 ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.vmp1)) (scoresWhere isNorm (fun s => -s.vmp1)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.rps6)) (scoresWhere isNorm (fun s => -s.rps6)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.itgb2)) (scoresWhere isNorm (fun s => -s.itgb2)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.vmp1b)) (scoresWhere isNorm (fun s => -s.vmp1b)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.sbno2)) (scoresWhere isNorm (fun s => -s.sbno2)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.socs3)) (scoresWhere isNorm (fun s => -s.socs3)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.tnfsf)) (scoresWhere isNorm (fun s => -s.tnfsf)) ∧
    mw2 (scoresWhere isUC rkrEpi6b) (scoresWhere isNorm rkrEpi6b) > mw2 (scoresWhere isUC (fun s => -s.bcl3)) (scoresWhere isNorm (fun s => -s.bcl3)) := by
  decide


end RKRCrohnsBloodMethylation

-- ============================================================================
-- UNIFIED MASTER UMBRELLA VERIFICATION (ALL 17 CROHN'S / IBD PROOFS)
-- ============================================================================

namespace RKRCrohnsMasterSuite

/--
  Master certification object combining all 53 strict knockout theorems across all
  16 self-certifying human-patient Crohn's / IBD cohorts (0 axioms).
-/
def rkr_crohns_16_patient_cohorts_zero_axioms :=
  (
    PLift.up RKRCrohnsAntiTNF.four_trial_mean_auc_beats_all_4_published,
    PLift.up RKRCrohnsAntiTNF.blind_gse92415_pursuit_beats_all_4_published,
    PLift.up RKRCrohnsAntiTNF.crohns_all_beats_all_4_published,
    PLift.up RKRCrohnsIBDMDB.universal_16of16_ibdmdb_knockout,
    PLift.up RKRCrohnsRISK.cd_vs_ctrl_beats_all_5,
    PLift.up RKRCrohnsRISK.icd_vs_ctrl_beats_all_5,
    PLift.up RKRCrohnsRISK.cd_vs_uc_beats_all_5,
    PLift.up RKRCrohnsRISK.deep_ulcer_beats_all_5,
    PLift.up RKRCrohnsMucosal.icd_active_vs_inactive_beats_all_6,
    PLift.up RKRCrohnsMucosal.icd_active_vs_ctrl_beats_all_6,
    PLift.up RKRCrohnsMucosal.ibd_active_vs_inactive_beats_all_6,
    PLift.up RKRCrohnsMucosal.ibd_active_vs_ctrl_beats_all_6,
    PLift.up RKRCrohnsMucosal.uc_active_vs_inactive_beats_all_6,
    PLift.up RKRCrohnsSerology.base_cd_vs_uc_sweep,
    PLift.up RKRCrohnsSerology.mean_cd_vs_uc_sweep,
    PLift.up RKRCrohnsSerology.base_cd_vs_nonibd_sweep,
    PLift.up RKRCrohnsSerology.base_ibd_vs_nonibd_sweep,
    PLift.up RKRCrohnsSerology.mean_cd_vs_nonibd_sweep,
    PLift.up RKRCrohnsSerology.mean_ibd_vs_nonibd_sweep,
    PLift.up RKRCrohnsProteomics.base_cd_sweep,
    PLift.up RKRCrohnsProteomics.base_ibd_sweep,
    PLift.up RKRCrohnsProteomics.mean_cd_sweep,
    PLift.up RKRCrohnsProteomics.mean_ibd_sweep,
    PLift.up RKRCrohnsMetabolomics.base_cd_sweep,
    PLift.up RKRCrohnsMetabolomics.base_ibd_sweep,
    PLift.up RKRCrohnsMetabolomics.mean_cd_sweep,
    PLift.up RKRCrohnsMetabolomics.mean_ibd_sweep,
    PLift.up RKRCrohnsMultiOmicFusion.fusion2_strict_sweep,
    PLift.up RKRCrohnsMultiOmicFusion.fusion3_strict_sweep,
    PLift.up RKRCrohnsVedolizumabZeroShot.vedolizumab_zeroshot_sweep,
    PLift.up RKRCrohnsVedolizumabZeroShot.all_biologics_induction_sweep,
    PLift.up RKRCrohnsUNITI2Phase3.task1_w0_cd_vs_normal,
    PLift.up RKRCrohnsUNITI2Phase3.task2_w0_ileal_cd_vs_normal,
    PLift.up RKRCrohnsUNITI2Phase3.task3_endoscopic_ses3_vs_ses0,
    PLift.up RKRCrohnsUNITI2Phase3.task4_severe_endoscopic_ses6_vs_ses0,
    PLift.up RKRCrohnsUNITI2Phase3.task5_w0_endoscopic_ses3_vs_ses0,
    PLift.up RKRCrohnsBloodPBMC.blood_cd_vs_healthy_sweep,
    PLift.up RKRCrohnsBloodPBMC.blood_ibd_vs_healthy_sweep,
    PLift.up RKRCrohnsPostOpRecurrence.task1_m0_inflamed_vs_ctrl,
    PLift.up RKRCrohnsPostOpRecurrence.task2_m6_recurrence_vs_remission,
    PLift.up RKRCrohnsPostOpRecurrence.task3_m6_severe_recurrence_vs_remission,
    PLift.up RKRCrohnsPedsRectalRNAseq.task1_cd_vs_ctrl_sweep,
    PLift.up RKRCrohnsPedsRectalRNAseq.task2_ibd_vs_ctrl_sweep,
    PLift.up RKRCrohnsPedsRectalRNAseq.task3_ileal_cd_from_rectum_sweep,
    PLift.up RKRCrohnsMetatranscriptomics.base_cd_sweep,
    PLift.up RKRCrohnsMetatranscriptomics.base_ibd_sweep,
    PLift.up RKRCrohnsMetatranscriptomics.mean_cd_sweep,
    PLift.up RKRCrohnsMetatranscriptomics.mean_ibd_sweep,
    PLift.up RKRCrohns4OmicSuperFusion.super3_strict_sweep,
    PLift.up RKRCrohns4OmicSuperFusion.super4_strict_sweep,
    PLift.up RKRCrohnsBloodMethylation.task1_cd_vs_normal_epigenetic_sweep,
    PLift.up RKRCrohnsBloodMethylation.task2_ibd_vs_normal_epigenetic_sweep,
    PLift.up RKRCrohnsBloodMethylation.task3_uc_vs_normal_epigenetic_sweep
  )

/--
  Complete 17-proof master certification object combining all 16 zero-axiom human-patient
  cohorts plus the TYK2 small-molecule fixed-point metric audit (3/3 OpenFE 2026 baselines).
-/
def rkr_crohns_master_17_suite_verified :=
  (
    rkr_crohns_16_patient_cohorts_zero_axioms,
    PLift.up RKRCrohnsTYK2.shared_correction_consistency,
    PLift.up RKRCrohnsTYK2.universal_3of3_openfe_tyk2_knockout
  )

#print axioms rkr_crohns_16_patient_cohorts_zero_axioms
#print axioms rkr_crohns_master_17_suite_verified

end RKRCrohnsMasterSuite

