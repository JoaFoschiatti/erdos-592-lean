import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s32 : Sector := tomaSector% "datos/U-s32.sec"
private theorem s32f0 : s32.bien maestro := by decide +kernel
private theorem s32f1 : s32.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s32f2 : s32.busca maestro s32.grupo.t.a s32.grupo.d.a s32.grupo.a := by decide +kernel
private theorem s32f3 : s32.busca maestro s32.grupo.t.b s32.grupo.d.b s32.grupo.l := by decide +kernel
private theorem s32f4 : s32.busca maestro s32.grupo.t.c s32.grupo.d.c s32.grupo.c := by decide +kernel
private theorem s32f5 : enlaza maestro s32.grupo.t s32.grupo.d 1 s32.grupo.u := by decide +kernel
private theorem s32f6 : enlaza maestro s32.grupo.t s32.grupo.d 2 s32.grupo.v := by decide +kernel
private theorem s32f7 : enlaza maestro s32.grupo.t s32.grupo.d 3 s32.grupo.w := by decide +kernel
private theorem s32f8 : exporta maestro s32.grupo.k s32.grupo.t s32.grupo.p := by decide +kernel

private theorem control32 : Completa maestro s32 :=
  ⟨s32f0,s32f1,s32f2,s32f3,s32f4,s32f5,s32f6,s32f7,s32f8⟩

noncomputable def bloque32 : Lote := ⟨s32.grupo.k,s32.grupo.p⟩
theorem valida32 : Lote.vale maestro bloque32 := control32.serie
#print axioms valida32

end Particion592.Nucleo.Superior
