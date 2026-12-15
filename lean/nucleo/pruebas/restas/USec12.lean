import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s12 : Sector := tomaSector% "datos/U-s12.sec"
private theorem s12f0 : s12.bien maestro := by decide +kernel
private theorem s12f1 : s12.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s12f2 : s12.busca maestro s12.grupo.t.a s12.grupo.d.a s12.grupo.a := by decide +kernel
private theorem s12f3 : s12.busca maestro s12.grupo.t.b s12.grupo.d.b s12.grupo.l := by decide +kernel
private theorem s12f4 : s12.busca maestro s12.grupo.t.c s12.grupo.d.c s12.grupo.c := by decide +kernel
private theorem s12f5 : enlaza maestro s12.grupo.t s12.grupo.d 1 s12.grupo.u := by decide +kernel
private theorem s12f6 : enlaza maestro s12.grupo.t s12.grupo.d 2 s12.grupo.v := by decide +kernel
private theorem s12f7 : enlaza maestro s12.grupo.t s12.grupo.d 3 s12.grupo.w := by decide +kernel
private theorem s12f8 : exporta maestro s12.grupo.k s12.grupo.t s12.grupo.p := by decide +kernel

private theorem control12 : Completa maestro s12 :=
  ⟨s12f0,s12f1,s12f2,s12f3,s12f4,s12f5,s12f6,s12f7,s12f8⟩

noncomputable def bloque12 : Lote := ⟨s12.grupo.k,s12.grupo.p⟩
theorem valida12 : Lote.vale maestro bloque12 := control12.serie
#print axioms valida12

end Particion592.Nucleo.Superior
