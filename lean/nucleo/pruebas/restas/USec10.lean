import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s10 : Sector := tomaSector% "datos/U-s10.sec"
private theorem s10f0 : s10.bien maestro := by decide +kernel
private theorem s10f1 : s10.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s10f2 : s10.busca maestro s10.grupo.t.a s10.grupo.d.a s10.grupo.a := by decide +kernel
private theorem s10f3 : s10.busca maestro s10.grupo.t.b s10.grupo.d.b s10.grupo.l := by decide +kernel
private theorem s10f4 : s10.busca maestro s10.grupo.t.c s10.grupo.d.c s10.grupo.c := by decide +kernel
private theorem s10f5 : enlaza maestro s10.grupo.t s10.grupo.d 1 s10.grupo.u := by decide +kernel
private theorem s10f6 : enlaza maestro s10.grupo.t s10.grupo.d 2 s10.grupo.v := by decide +kernel
private theorem s10f7 : enlaza maestro s10.grupo.t s10.grupo.d 3 s10.grupo.w := by decide +kernel
private theorem s10f8 : exporta maestro s10.grupo.k s10.grupo.t s10.grupo.p := by decide +kernel

private theorem control10 : Completa maestro s10 :=
  ⟨s10f0,s10f1,s10f2,s10f3,s10f4,s10f5,s10f6,s10f7,s10f8⟩

noncomputable def bloque10 : Lote := ⟨s10.grupo.k,s10.grupo.p⟩
theorem valida10 : Lote.vale maestro bloque10 := control10.serie
#print axioms valida10

end Particion592.Nucleo.Superior
