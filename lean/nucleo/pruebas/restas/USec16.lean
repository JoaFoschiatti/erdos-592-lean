import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s16 : Sector := tomaSector% "datos/U-s16.sec"
private theorem s16f0 : s16.bien maestro := by decide +kernel
private theorem s16f1 : s16.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s16f2 : s16.busca maestro s16.grupo.t.a s16.grupo.d.a s16.grupo.a := by decide +kernel
private theorem s16f3 : s16.busca maestro s16.grupo.t.b s16.grupo.d.b s16.grupo.l := by decide +kernel
private theorem s16f4 : s16.busca maestro s16.grupo.t.c s16.grupo.d.c s16.grupo.c := by decide +kernel
private theorem s16f5 : enlaza maestro s16.grupo.t s16.grupo.d 1 s16.grupo.u := by decide +kernel
private theorem s16f6 : enlaza maestro s16.grupo.t s16.grupo.d 2 s16.grupo.v := by decide +kernel
private theorem s16f7 : enlaza maestro s16.grupo.t s16.grupo.d 3 s16.grupo.w := by decide +kernel
private theorem s16f8 : exporta maestro s16.grupo.k s16.grupo.t s16.grupo.p := by decide +kernel

private theorem control16 : Completa maestro s16 :=
  ⟨s16f0,s16f1,s16f2,s16f3,s16f4,s16f5,s16f6,s16f7,s16f8⟩

noncomputable def bloque16 : Lote := ⟨s16.grupo.k,s16.grupo.p⟩
theorem valida16 : Lote.vale maestro bloque16 := control16.serie
#print axioms valida16

end Particion592.Nucleo.Superior
