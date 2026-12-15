import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s28 : Sector := tomaSector% "datos/U-s28.sec"
private theorem s28f0 : s28.bien maestro := by decide +kernel
private theorem s28f1 : s28.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s28f2 : s28.busca maestro s28.grupo.t.a s28.grupo.d.a s28.grupo.a := by decide +kernel
private theorem s28f3 : s28.busca maestro s28.grupo.t.b s28.grupo.d.b s28.grupo.l := by decide +kernel
private theorem s28f4 : s28.busca maestro s28.grupo.t.c s28.grupo.d.c s28.grupo.c := by decide +kernel
private theorem s28f5 : enlaza maestro s28.grupo.t s28.grupo.d 1 s28.grupo.u := by decide +kernel
private theorem s28f6 : enlaza maestro s28.grupo.t s28.grupo.d 2 s28.grupo.v := by decide +kernel
private theorem s28f7 : enlaza maestro s28.grupo.t s28.grupo.d 3 s28.grupo.w := by decide +kernel
private theorem s28f8 : exporta maestro s28.grupo.k s28.grupo.t s28.grupo.p := by decide +kernel

private theorem control28 : Completa maestro s28 :=
  ⟨s28f0,s28f1,s28f2,s28f3,s28f4,s28f5,s28f6,s28f7,s28f8⟩

noncomputable def bloque28 : Lote := ⟨s28.grupo.k,s28.grupo.p⟩
theorem valida28 : Lote.vale maestro bloque28 := control28.serie
#print axioms valida28

end Particion592.Nucleo.Superior
