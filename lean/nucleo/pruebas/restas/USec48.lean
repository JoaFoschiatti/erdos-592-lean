import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s48 : Sector := tomaSector% "datos/U-s48.sec"
private theorem s48f0 : s48.bien maestro := by decide +kernel
private theorem s48f1 : s48.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s48f2 : s48.busca maestro s48.grupo.t.a s48.grupo.d.a s48.grupo.a := by decide +kernel
private theorem s48f3 : s48.busca maestro s48.grupo.t.b s48.grupo.d.b s48.grupo.l := by decide +kernel
private theorem s48f4 : s48.busca maestro s48.grupo.t.c s48.grupo.d.c s48.grupo.c := by decide +kernel
private theorem s48f5 : enlaza maestro s48.grupo.t s48.grupo.d 1 s48.grupo.u := by decide +kernel
private theorem s48f6 : enlaza maestro s48.grupo.t s48.grupo.d 2 s48.grupo.v := by decide +kernel
private theorem s48f7 : enlaza maestro s48.grupo.t s48.grupo.d 3 s48.grupo.w := by decide +kernel
private theorem s48f8 : exporta maestro s48.grupo.k s48.grupo.t s48.grupo.p := by decide +kernel

private theorem control48 : Completa maestro s48 :=
  ⟨s48f0,s48f1,s48f2,s48f3,s48f4,s48f5,s48f6,s48f7,s48f8⟩

noncomputable def bloque48 : Lote := ⟨s48.grupo.k,s48.grupo.p⟩
theorem valida48 : Lote.vale maestro bloque48 := control48.serie
#print axioms valida48

end Particion592.Nucleo.Superior
