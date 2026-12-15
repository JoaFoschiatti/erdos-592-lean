import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s13 : Sector := tomaSector% "datos/U-s13.sec"
private theorem s13f0 : s13.bien maestro := by decide +kernel
private theorem s13f1 : s13.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s13f2 : s13.busca maestro s13.grupo.t.a s13.grupo.d.a s13.grupo.a := by decide +kernel
private theorem s13f3 : s13.busca maestro s13.grupo.t.b s13.grupo.d.b s13.grupo.l := by decide +kernel
private theorem s13f4 : s13.busca maestro s13.grupo.t.c s13.grupo.d.c s13.grupo.c := by decide +kernel
private theorem s13f5 : enlaza maestro s13.grupo.t s13.grupo.d 1 s13.grupo.u := by decide +kernel
private theorem s13f6 : enlaza maestro s13.grupo.t s13.grupo.d 2 s13.grupo.v := by decide +kernel
private theorem s13f7 : enlaza maestro s13.grupo.t s13.grupo.d 3 s13.grupo.w := by decide +kernel
private theorem s13f8 : exporta maestro s13.grupo.k s13.grupo.t s13.grupo.p := by decide +kernel

private theorem control13 : Completa maestro s13 :=
  ⟨s13f0,s13f1,s13f2,s13f3,s13f4,s13f5,s13f6,s13f7,s13f8⟩

noncomputable def bloque13 : Lote := ⟨s13.grupo.k,s13.grupo.p⟩
theorem valida13 : Lote.vale maestro bloque13 := control13.serie
#print axioms valida13

end Particion592.Nucleo.Superior
