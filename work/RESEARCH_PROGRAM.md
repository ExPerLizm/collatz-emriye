# Collatz–Emriye Araştırma Programı — Günlük 2 Saat Döngüsü

**Başlatma:** Her oturumda kullanıcı "araştırma programı devam" der; ajan aşağıdaki **İş Kuyruğu** tablosunun bir sonraki `READY` işini alır (çalışanlar `DONE`, bekleyenler `BLOCKED`), tamamlar, mühürler, sıradakini `READY` yapar. Her iş: 0 sorry, temiz derleme, SHA256SUMS mühürü, LEDGER kaydı.

**Günlük bütçe (120 dk):**
- 0–10 dk: LEDGER + git log oku, son oturumun açık noktasını kapat
- 10–90 dk: bir kuyruk işi (paralel alt-ajanlarla büyütülebilir)
- 90–110 dk: derleme + `sha256sum` mührü + commit/push
- 110–120 dk: LEDGER'e "Seal Entry" + sonraki işi `READY` işaretle

**Haftalık ritim:**
- Pzt/Çar/Cum: Lean kanıt işleri (P-öncelikli)
- Sal/Per: literatür taraması + deneysel doğrulama (`work/tmp_verify/`)
- Cmt: denetim — REFEREE_AUDIT tarzı bağımsız gözden geçirme, sadece belge
- Paz: hiçbir şey ekleme; açık çekirdeği yeniden formüle etme denemesi

---

## İş Kuyruğu (öncelik sırasıyla)

### Q1 — [DONE 2026-12-24] Stream-tabanlı ℤ₂ modülü (BL tam ifadesi için altyapı)
`work/z2_streams.lean` (yeni): `Z2 := { w : Nat → Nat // ∀ k, w(k+1) % 2^k = w k }` — uyumlu artıklar ailesi. Görevler: `Z2.ofNat`, `Z2.digits`, mod-2^k izdüşümü, `Q∞`'in bit-hesaplanabilirliği (`citer_add_pow2_mul` ile mod-2^k bağımlılığı), `Q∞` sürjeksiyonunun sonlu-önek diyagonal argümanı. **Kabul:** dosya 0 sorry derlenir; `everett_surj`'in sonsuz karşılığı en az bir ara lemma olarak ispatlanır. **Boyut:** ~250–400 satır.

### Q2 — [DONE 2026-12-24] P1'e yönelik koşullu indirgeme zinciri
`work/conditional_p1.lean`: `PadicLogBound C` + ek makul hipotezler (ör. `RepayDensityBound`) altında `¬ orbitUnbounded` ispatı denemesi — zincirin hangi halkasının eksik kaldığını `OpenObligations`-tarzı `Prop` kayıtlarıyla belgele. Amaç: ispat değil, **minimal eksik halkanın makine-okunur listesi**. **Kabul:** en az bir zincir halkası ispatlı + kalan boşluklar isimli `Prop` olarak. **Boyut:** ~150–250 satır.

### Q3 — [DONE 2026-12-24] Empirik P1 taraması
`work/verify_p1_scan.py`: 2^24'e kadar tüm tohumlarda parite kelimesi periyot tespiti + `u_j` büyüme oranı `A_j/C_j` histogramı; `density_bound`'un `3^{A_j} ≤ u_j 2^{C_j}` doygunluk oranını ölç (ne kadar sıkı?). Çıktı: `work/P1_SCAN.md` + LEDGER. **Kabul:** 0 ihlal + istatistik tablosu.

### Q4 — [READY] mod-1024 eleği (sınır testi)
mod-512'de ölüm yoktu; mod-1024'te (k=10) ölüm olup olmadığını hesapla (3^o < 1024 ⇒ o ≤ 6). Ölümler varsa `minimal_counterexample.lean`'e descent teoremleri ekle; yoksa LEDGER'e "sınır mod-1024'te de" kaydı. **Kabul:** survivor kümesi + (varsa) 0-sorry descent teoremleri.

### Q5 — [BLOCKED→Q1] `Q∞` ℤ₂'de bijeksiyon + Φ formülü
Q1 sonrası. `Φ(Σ2^{dᵢ}) = −Σ 2^{dᵢ}3^{−i−1}` (Bernstein formülü) — işaretli ℤ₂ değerleri gerekir; zorluk yüksek, önce Q1 raporu okunmalı.

### Q6 — [DONE 2026-12-24] Periyodik kelime → çevrim yapısı (P2 tarafı)
`periodicity_core.lean`'e ekle: `orbitReturns x` + başlangıç konumu periyot içinde → `orbitReturns (citer N x)` kalıtımı; minimal çevrim uzunluğu `P` için `3^s < 2^P` zorunluluğu (`iterate_word_identity` + `citer P y = y`'den `2^P y = 3^s y + c` ⇒ `(2^P−3^s)y = c` — işaret analizi). **Kabul:** `cycle_mult_bound : orbitReturns x → 3^{oddCount} < 2^P ∨ ...` şeklinde en az bir yeni teorem. **Boyut:** ~100–150 satır.

### Q7 — [DONE 2026-12-24] LEDGER/README arkeolojisi
`EMRIYE_BRIDGE_REV_20261208.md`, eski `AlpogeClosurePackage` referansları, `index.html` repo listesi — bayat isim/iddia taraması; hepsini ya güncelle ya "tarihsel kayıt" etiketiyle işaretle.

### Q8 — [HOLD] Zilber–Pink / aritmetik geometri köprüsü
Dış koleksiyon repoda yok; ancak üreteç polinomları `work/`'e taşınabilir mi araştır (sadece literatür notu, kod değil). P1/P2 kapanmadan düşük öncelik.

---

## Kalite kuralları (her iş için)
1. `lake env lean <dosya>` exit 0, `sorry`/`axiom`/`admit` yok
2. `SHA256SUMS.txt` LF-blob hash ile güncel (`git show HEAD:<f> | sha256sum` karşılaştır)
3. LEDGER'a Seal Entry: ne ispatlandı, ne açık kaldı, hangi ajan bulgusu kullanıldı
4. Yeni `.lean` dosyası `work/` altına; modül import'u gerekiyorsa `verify.yml`'deki `.olean`+`LEAN_PATH` kalıbını takip et
5. Belge metni asla ispatlanmamış şeyi ispatlı gibi sunmaz (hakem dersi)
6. Ampirik iddia → `work/tmp_verify/` altında tekrarlanabilir script + 0-ihlal raporu

## Açık çekirdek referansı (değişmez)
- **P1:** `∀ x, orbitUnbounded x → False` ⟺ Bernstein–Lagarias Periyodisite Sanısı (ℕ-kısıtı)
- **P2:** nontrivial çevrim yok
- İkisi de kapatılmadan "Collatz ispatı" iddiası YOK — program çıktısı araştırma çerçevesi derinleştirmesidir.
