import LocCaso9
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso9
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg3extra : Nat := tomaNumero% "datos/P9-3.extra"
noncomputable def pg3M : Mundo := presenta baseL 3 pg3extra

private noncomputable def pg3G : Grupo := tomaGrupo% "datos/P9-3.serie"
private theorem pg3Gf0 : pg3G.t.bien pg3M.n pg3M.w := by decide +kernel
private theorem pg3Gf1 : buscar pg3M pg3G.b pg3G.mascara pg3G.t.a pg3G.d.a pg3G.a := by decide +kernel
private theorem pg3Gf2 : buscar pg3M pg3G.b pg3G.mascara pg3G.t.b pg3G.d.b pg3G.l := by decide +kernel
private theorem pg3Gf3 : buscar pg3M pg3G.b pg3G.mascara pg3G.t.c pg3G.d.c pg3G.c := by decide +kernel
private theorem pg3Gf4 : enlaza pg3M pg3G.t pg3G.d 1 pg3G.u := by decide +kernel
private theorem pg3Gf5 : enlaza pg3M pg3G.t pg3G.d 2 pg3G.v := by decide +kernel
private theorem pg3Gf6 : enlaza pg3M pg3G.t pg3G.d 3 pg3G.w := by decide +kernel
private theorem reglaspg3G : Reglas pg3M pg3G :=
  ⟨pg3Gf0,pg3Gf1,pg3Gf2,pg3Gf3,pg3Gf4,pg3Gf5,pg3Gf6⟩

private noncomputable def pg3F : Placa := tomaPlaca% "datos/P9-3.placa"
private theorem pg3Ff0 : pg3F.normal := by decide +kernel
private theorem pg3Ff1 : sinLetras pg3F.n pg3F.nodos := by decide +kernel
private theorem pg3Ff2 : pg3F.giros := by decide +kernel
private theorem pg3Ff3 : seguidas pg3F.m pg3F.nodos pg3F.cola pg3F.reforzar := by decide +kernel
private theorem pg3Ff4 : presenteEn pg3F.n pg3F.nodos pg3F.pago pg3F.acierto := by decide +kernel
private theorem pg3Ff5 : presenteEn pg3F.n pg3F.nodos pg3F.falta pg3F.fallo := by decide +kernel
private theorem pg3Ff6 : buscar pg3M pg3G.b pg3G.mascara pg3F.idiomas pg3F.destinos pg3F.busqueda := by decide +kernel
private theorem pg3Ff7 : saltos pg3M pg3F.n pg3F.nodos pg3F.falta pg3F.idiomas pg3F.destinos := by decide +kernel
private theorem pg3Ff8 : bordes pg3M.n pg3F.n pg3G.t pg3F.nodos pg3F.pago pg3F.cola := by decide +kernel
private theorem pg3Ff9 : pg3F.publica := by decide +kernel
private theorem listapg3F : Lista pg3M pg3G pg3F :=
  ⟨pg3Ff0,pg3Ff1,pg3Ff2,pg3Ff3,pg3Ff4,pg3Ff5,pg3Ff6,pg3Ff7,pg3Ff8,pg3Ff9⟩

private noncomputable def pg3T : TablaProducto := tomaProducto% "datos/P9-3.prod"
private theorem pg3Tf0 : pg3M.w=28 := by decide +kernel
private theorem pg3Tf1 : acaba pg3M.n pg3T.t := by decide +kernel
private theorem pg3Tf2 : registro pg3M.m pg3T.inicio.cant pg3T.t pg3T.inicio.datos := by decide +kernel
private theorem pg3Tf3 : indica pg3M.m pg3T.lista pg3T.inicio.control := by decide +kernel
private theorem pg3Tf4 : carga pg3M.m pg3T.lista pg3T.t pg3T.v pg3T.completar := by decide +kernel
private theorem pg3Tf5 : buscar pg3M pg3T.b pg3T.mascara pg3T.t.a pg3T.d.x pg3T.da := by decide +kernel
private theorem pg3Tf6 : buscar pg3M pg3T.b pg3T.mascara pg3T.t.b pg3T.d.y pg3T.db := by decide +kernel
private theorem pg3Tf7 : enLetra pg3M pg3T.t pg3T.d 1 pg3T.uno := by decide +kernel
private theorem pg3Tf8 : enLetra pg3M pg3T.t pg3T.d 2 pg3T.dos := by decide +kernel
private theorem pg3Tf9 : enLetra pg3M pg3T.t pg3T.d 3 pg3T.tres := by decide +kernel
private theorem pg3Tf10 : porTres pg3M pg3T.t pg3T.v pg3T.d pg3T.separador := by decide +kernel
private theorem prodpg3T : Probada pg3M pg3T :=
  ⟨pg3Tf0,pg3Tf1,pg3Tf2,pg3Tf3,pg3Tf4,pg3Tf5,pg3Tf6,pg3Tf7,pg3Tf8,pg3Tf9,pg3Tf10⟩

private noncomputable def pg3Y0 : Coleccion Testigo := tomaTestigos% "datos/P9-3-0.ped"
private theorem okpg3Y0 : pg3Y0.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y1 : Coleccion Testigo := tomaTestigos% "datos/P9-3-1.ped"
private theorem okpg3Y1 : pg3Y1.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y2 : Coleccion Testigo := tomaTestigos% "datos/P9-3-2.ped"
private theorem okpg3Y2 : pg3Y2.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y3 : Coleccion Testigo := tomaTestigos% "datos/P9-3-3.ped"
private theorem okpg3Y3 : pg3Y3.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y4 : Coleccion Testigo := tomaTestigos% "datos/P9-3-4.ped"
private theorem okpg3Y4 : pg3Y4.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y5 : Coleccion Testigo := tomaTestigos% "datos/P9-3-5.ped"
private theorem okpg3Y5 : pg3Y5.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

private noncomputable def pg3Y6 : Coleccion Testigo := tomaTestigos% "datos/P9-3-6.ped"
private theorem okpg3Y6 : pg3Y6.todas
    (Testigo.ver columnas pg3F.carta pg3T.inicio sinGiros) := by decide +kernel

noncomputable def pg3Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg3Y0) (Coleccion.rama (bancoP pg3Y1) (bancoP pg3Y2))) (Coleccion.rama (Coleccion.rama (bancoP pg3Y3) (bancoP pg3Y4)) (Coleccion.rama (bancoP pg3Y5) (bancoP pg3Y6))))

theorem pg3Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg3M A 3) :
    Acredita (Excepcion A columnas) pg3Banco := by
  have a := listapg3F.menu reglaspg3G (M:=A) h
  have u := prodpg3T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg3Y0) (acreditar (aceptaP z a u (no_gira _) okpg3Y1) (aceptaP z a u (no_gira _) okpg3Y2))) (acreditar (acreditar (aceptaP z a u (no_gira _) okpg3Y3) (aceptaP z a u (no_gira _) okpg3Y4)) (acreditar (aceptaP z a u (no_gira _) okpg3Y5) (aceptaP z a u (no_gira _) okpg3Y6))))

#print axioms pg3Verificado

end Particion592.Nucleo.Caso9
