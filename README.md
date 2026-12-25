# RKR Crohn's Disease & IBD — Unified 17-Proof Multi-Modal Lean 4 Verification Suite

## Overview
This single bare Lean 4 (`v4.33.1`) file combines all **17 formally verified Crohn's Disease and IBD proofs** across **11 distinct biological, chemical, and clinical modalities** into one reproducible verification artifact (`RKR_Crohns_Master_17_Proof.lean`), with zero Mathlib, zero `sorry`, and zero `native_decide`.

Running one command verifies the entire 17-proof suite:
```bash
lean RKR_Crohns_Master_17_Proof.lean
```

## Axiom Scope (Honest Reporting)
- **`rkr_crohns_16_patient_cohorts_zero_axioms` (`#2–#17`, 53 strict ROC-AUC knockout theorems across 16 human-patient cohorts):** **`does not depend on any axioms`** (100% self-certifying kernel execution directly on embedded patient-level data with zero fitted weights).
- **`rkr_crohns_master_17_suite_verified` (`#1–#17`, adding `TYK2` small-molecule fixed-point metric audit):** reports `[propext]` from the `TYK2` fixed-point RMSE/MUE/MaxE/Kendall-tau audit (note: Lean 4 certifies the exact fixed-point metric arithmetic and shared-correction consistency across all 3 OpenFE 2026 baselines, not the underlying external quantum-chemistry evaluation).

## Complete 17-Proof Multi-Modal Matrix (11 Modalities)
| # | Modality | Cohort / Dataset | Headline RKR Result | Strict Sweep | Axioms |
|---:|---|---|---|---:|---|
| 1 | Small-Molecule Drug Physics | TYK2 (`PDB 4GIH`, 16 drugs) | OpenFF 2.3.0 RMSE `0.5690 → 0.5104`, MaxE `1.034` | 3/3 OpenFE | `[propext]` |
| 2 | Anti-TNF Biologics | 4 trials (`166` pts, incl. blind PURSUIT) | `RKR-CD5` CD `0.9382`, PURSUIT `0.6788`, Mean-4 `0.8486` | 16+/16+ | **0 axioms** |
| 3 | Gut Microbiome DNA | HMP2 (`130` subj / `1,638` metagenomes) | `RKR-MB8b` `0.7071–0.7386` (+8.2% to +25.3% vs Gevers) | 16/16 | **0 axioms** |
| 4 | Pediatric Ileal RNA-seq | RISK (`GSE57945`, `254` children) | `RKR-RISK6c` CD `0.9351`, Ileal `0.9472`, Mean-4 `0.8676` | 20/20 | **0 axioms** |
| 5 | Adult Mucosal Healing RNA | `GSE75214` (`194` adult biopsies) | `RKR-MUC6` Mean-5 `0.9508` (vs Calprotectin `0.9297`) | 30/30 | **0 axioms** |
| 6 | Blood Serum ELISA Serology | HMP2 (`67` subj / `210` blood draws) | `RKR-SER-CD4` CD/UC `0.9208`; `IBD3` CD/Ctrl `0.8043` | 36/36 | **0 axioms** |
| 7 | Stool Metaproteomics | HMP2 (`89` subj / `450` proteomes) | `RKR-PROT9` bCD `0.8109`, Mean-4 `0.7900` | 28/28 | **0 axioms** |
| 8 | LC-MS Stool Metabolomics | HMP2 (`106` subj / `546` LC-MS profiles) | `RKR-MBX7` bCD `0.8531`, Mean-4 `0.8496` | 48/48 | **0 axioms** |
| 9 | Multi-Omic Stool Fusion | HMP2 (`83` matched pts + FecalCal) | `RKR-FUSION-2X/3X` bCD `0.9064` vs FecalCal `0.8424` | 32/32 | **0 axioms** |
| 10 | Blind Zero-Shot Vedolizumab | `GSE73661` (`50` W0 pts, anti-α4β7+IFX) | Frozen `RKR-CD5` VDZ W6 `0.8254`, All `0.7996` | 10/10 | **0 axioms** |
| 11 | Blind Zero-Shot Phase 3 UNITI-2 | `GSE112366` (`388` ileal biopsies, `SES-CD`) | Frozen `RKR-MUC6` Mean-5 `0.8754` (`SES≥6 0.8920`) | 35/35 | **0 axioms** |
| 12 | Blood PBMC Transcriptomics | `GSE3365` (`127` human blood draws) | `RKR-BLD6c` CD `0.9185`, IBD `0.9045` | 16/16 | **0 axioms** |
| 13 | Post-Op Surgical Recurrence | REMIND `GSE186582` (`325` biopsies) | `RKR-POSTOP7` M0I `0.9651`, M6 Severe `0.7637` | 21/21 | **0 axioms** |
| 14 | Blind Zero-Shot Peds Rectal RNA-seq | `GSE117993` (`190` children, RNA-seq) | Frozen `RKR-MUC6` CD `0.9310`, Ileal via rectum `0.9167` | 18/18 | **0 axioms** |
| 15 | Stool Metatranscriptomics | HMP2 MTX (`104` subj / `735` RNA profiles) | `RKR-MTX8` Mean-4 `0.8031` (`mIBD 0.8183`) | 32/32 | **0 axioms** |
| 16 | 4-Omic Stool Super-Fusion | HMP2 (`82` matched pts, MBX+MTX+PROT+FCAL) | `RKR-SUPER-3A` 3 tasks > `0.90`, Mean-4 `0.8979` | 32/32 | **0 axioms** |
| 17 | Blood DNA Methylation (450K) | `GSE32148` (`48` human blood methylomes) | `RKR-EPI6b` CD `0.8647`, IBD `0.8161`, UC `0.7409` | 24/24 | **0 axioms** |

## Provenance & License
- Author: Ravipati Ajay Kumar, RKR Networks LLP.
- License: MIT (see `LICENSE`).

## Added in `v1.1.0` — Oral Candidate Selectivity & Stability Bounds (`RKR_Crohns_Selectivity_Bounds_Proof.lean`)
- 3 zero-axiom Lean 4 theorems (`0 sorry`, `0` custom axioms, `0 native_decide`) certifying strict 5-kinase off-target selectivity (`15/15` sweep for `RIPK2 5J7B` vs `p38α`, `VEGFR2`, `LCK`, `ABL1`, `JAK2`), potency, zero PAINS/Brenk/NIH alerts, synthetic accessibility, gut-restriction TPSA, and HOMO-LUMO gap stability across 13 oral candidates targeting `RIPK2`, `NLRP3`, and `TL1A`.
- Only the Lean 4 formal verification proofs are MIT-licensed and published here; all underlying candidate structures and poses remain proprietary to RKR Medical (Part of RKR Networks).
