/-
  MATH v1.0.0 — Pure Topological, Lie & Complexity Classification ABI Schema Compiler
  ===================================================================================
  Consumes domain-free `../FLOW/{core,sdk}` (`Flow.Schema`) to configure the 256-slot
  `16,384B` `mathArenaSchema` and emit zero-`memcpy` `build/math_schema_abi.h`.
  ZERO local definitions of theorems, lemmas, or axioms.
-/
import Flow.Schema

namespace Math

open Flow.Schema

def hdrLayout : CellLayout64 :=
  CellLayout64.stdHeader64 "hdr" "MathHeader64" "flags"
    ["dim_max", "num_lattices", "num_complexes", "merkle_root"]

def latticeMetaLayout : CellLayout64 :=
  CellLayout64.packed64 "lattice_meta" "MathLatticeMeta64" "lattice_meta"
    [ ("rank", .u32, 1)
    , ("b_plus", .u32, 1)
    , ("b_minus", .u32, 1)
    , ("is_even", .u32, 1)
    , ("is_unimodular", .u32, 1)
    , ("obstruction_flags", .u32, 1)
    , ("det", .i64, 1)
    , ("signature", .i64, 1)
    , ("e8_copies", .i32, 1)
    , ("h_copies", .i32, 1)
    , ("pad0", .u64, 1)
    , ("pad1", .u64, 1)
    ]

def homologyMetaLayout : CellLayout64 :=
  CellLayout64.packed64 "homology_meta" "MathHomologyMeta64" "homology_meta"
    [ ("max_dim", .u32, 1)
    , ("euler_f", .i32, 1)
    , ("euler_b", .i32, 1)
    , ("euler_ok", .u32, 1)
    , ("chain_sq_ok", .u32, 1)
    , ("torsion_count", .u32, 1)
    , ("betti0", .u32, 1)
    , ("betti1", .u32, 1)
    , ("betti2", .u32, 1)
    , ("betti3", .u32, 1)
    , ("betti4", .u32, 1)
    , ("h1_torsion_0", .u32, 1)
    , ("h1_torsion_1", .u32, 1)
    , ("h2_torsion_0", .u32, 1)
    , ("pad0", .u64, 1)
    ]

def surgeryMetaLayout : CellLayout64 :=
  CellLayout64.packed64 "surgery_meta" "MathSurgeryMeta64" "surgery_meta"
    [ ("dim", .u32, 1)
    , ("pi1_trivial", .u32, 1)
    , ("l_group_kind", .u32, 1)
    , ("exotic_spheres", .u32, 1)
    , ("decidable_class", .u32, 1)
    , ("reserved_pad", .u32, 1)
    , ("mdl_inv_bits", .u64, 1)
    , ("mdl_tri_bits", .u64, 1)
    , ("pad0", .u64, 1)
    , ("pad1", .u64, 1)
    , ("pad2", .u64, 1)
    ]

def atlasMetaLayout : CellLayout64 :=
  CellLayout64.packed64 "atlas_meta" "MathAtlasMeta64" "atlas_meta"
    [ ("knot_det", .i64, 1)
    , ("perm_val", .i64, 1)
    , ("det_val", .i64, 1)
    , ("knot_sig", .i32, 1)
    , ("knot_chiral", .u32, 1)
    , ("lie_dim", .u32, 1)
    , ("lie_roots", .u32, 1)
    , ("lie_cartan_det", .u32, 1)
    , ("strassen_gap", .u32, 1)
    , ("quadrant", .u32, 1)
    , ("pad0", .u32, 1)
    , ("pad1", .u64, 1)
    ]

def mathArenaSchema : ArenaSpec where
  cPrefix         := "math_schema"
  headerGuard     := "MATH_SCHEMA_ABI_H"
  totalCells      := 256
  cCellUnionName  := "MathCell64"
  cArenaMapName   := "MathArenaMap"
  cArenaUnionName := "MathArena"
  regions :=
    [ { name := "hdr"
      , baseSlot := 0
      , count := 1
      , cSlotMacro := "MATH_SLOT_HDR"
      , mapDecl := "MathHeader64 hdr;"
      }
    , { name := "lattice_meta"
      , baseSlot := 1
      , count := 8
      , cSlotMacro := "MATH_SLOT_LATTICE_META_BASE"
      , cCountMacro := "MATH_COUNT_LATTICE_META"
      , mapDecl := "MathLatticeMeta64 lattice_meta[MATH_COUNT_LATTICE_META];"
      }
    , { name := "homology_meta"
      , baseSlot := 9
      , count := 8
      , cSlotMacro := "MATH_SLOT_HOMOLOGY_META_BASE"
      , cCountMacro := "MATH_COUNT_HOMOLOGY_META"
      , mapDecl := "MathHomologyMeta64 homology_meta[MATH_COUNT_HOMOLOGY_META];"
      }
    , { name := "surgery_meta"
      , baseSlot := 17
      , count := 8
      , cSlotMacro := "MATH_SLOT_SURGERY_META_BASE"
      , cCountMacro := "MATH_COUNT_SURGERY_META"
      , mapDecl := "MathSurgeryMeta64 surgery_meta[MATH_COUNT_SURGERY_META];"
      }
    , { name := "atlas_meta"
      , baseSlot := 25
      , count := 8
      , cSlotMacro := "MATH_SLOT_ATLAS_META_BASE"
      , cCountMacro := "MATH_COUNT_ATLAS_META"
      , mapDecl := "MathAtlasMeta64 atlas_meta[MATH_COUNT_ATLAS_META];"
      }
    , { name := "aux"
      , baseSlot := 33
      , count := 223
      , cSlotMacro := "MATH_SLOT_AUX_BASE"
      , cCountMacro := "MATH_MAX_AUX"
      , mapDecl := "uint64_t aux[MATH_MAX_AUX][8];"
      }
    ]
  layouts :=
    [ hdrLayout
    , latticeMetaLayout
    , homologyMetaLayout
    , surgeryMetaLayout
    , atlasMetaLayout
    ]

def emitSchemaOnly (outPath : System.FilePath) : IO Unit := do
  let ok ← ArenaSpec.emitC17HeaderChecked outPath mathArenaSchema
  if !ok then
    throw <| IO.userError s!"Math: ArenaSpec verification failed emitting {outPath}"

end Math

def main (args : List String) : IO Unit := do
  match args with
  | ["emit-schema", outPath] => Math.emitSchemaOnly outPath
  | _ => Math.emitSchemaOnly "build/math_schema_abi.h"
