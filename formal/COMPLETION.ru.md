# О раннем введении цветов в DSATUR

Формальные доказательства к [препринту](../paper/dsatur-early-colors-ru.pdf) Ярослава Бондаренко, 29 декабря 2026 года.

## Как повторить проверку

В архиве исходники находятся в папке `formal`. Установите Lean через elan, Python 3 и Git. В папке `formal` выполните

```sh
lake exe cache get
python3 -B check_completion.py --clean --paranoid
```

Первая команда загружает зависимости Mathlib. Файлы `lean-toolchain` и `lake-manifest.json` фиксируют Lean 4.37.1 и версии зависимостей. Установка пакетов требует доступа к сети. Не меняйте манифест перед сравнением с протоколом.

Вторая команда переносит исходники в новую временную папку и заново собирает все шесть библиотек проекта. Из старой сборки используются только внешние пакеты. Проверка сверяет состав исходников, печатает типы основных теорем, запрашивает у Lean аксиомы именованных доказательств и проверяет, что все модули входят в дерево импортов `Completion`. После этого `leanchecker` и `leanchecker-paranoid` повторно проверяют модуль с его зависимостями в режиме `--fresh`.

В конце протокола ожидаются пять сообщений об ошибках. Во входном контрольном примере строка 3 должна пройти, а заведомо ложные высказывания в строках 4–8 должны быть отклонены. Последние два контроля подставляют неверный коэффициент при квадрате и ошибочный номер хода. При успехе код возврата равен нулю и последняя строка начинается с `PASS`.

При проверке зависимостей разрешены только стандартные `propext`, `Classical.choice` и `Quot.sound`. Сценарий дополнительно просматривает тексты на наличие пропусков доказательств и непроверяемых расширений. Число в строке `Checked … named theorems` учитывает все именованные теоремы и леммы в шести библиотеках, включая вспомогательные.

Чтобы вывести формулировки и проверить дополнительный модуль после установки зависимостей, выполните

```sh
lake build Completion
lake env lean CompletionStatements.lean
lake env python3 -B verify_short.py
```

Проверка модуля [ShortBounds.lean](ShortBounds.lean) выполняется отдельно после сборки Completion. Она охватывает 80 именованных утверждений, проверяет их аксиомы и повторяет проверку с помощью leanchecker и leanchecker-paranoid. Результаты можно сверить с [основным](../completion-audit.txt) и [дополнительным](../short-bounds-audit.txt) протоколами.

## Как читать формализацию

Во всех именах ниже опущено начало `EarlyColors.`. Приоритет задан инъективной функцией ρ из вершин в натуральные числа. Бо́льший ранг выигрывает при равенстве насыщенности и степени. Флаг `false` означает исходную степень, `true` — остаточную. Цвета представлены элементами `Fin k`. Значение `Graph.Trace d ρ f S t` означает, что при следовании раскраске f из уже окрашенного множества S сделано t ранних введений.

Для каждого порядка в графе с добавленным ребром разрешено выбрать свою оптимальную раскраску. В `Graph.MaxDrop` этот порядок кванторов задан явно. Там же проверяются отсутствие добавляемого ребра в первом графе, связность, хроматическое число и равенство множеств оптимальных раскрасок. В определениях минимумов `Paper.least` возвращает ноль для пустого множества. В доказанных диапазонах существование соответствующих графов устанавливается отдельно.

| Часть препринта | Основные определения и теоремы |
|---|---|
| § 1. Правила DSATUR и цена | [`Graph.Win`](Completion/Engine.lean#L19), [`Graph.residual`](Completion/Engine.lean#L15), [`Graph.Trace`](Completion/Engine.lean#L26), [`Paper.feasible`](Completion/Statement.lean#L14), [`Paper.priceMin`](Completion/Statement.lean#L17), [`Paper.extremal_iff`](Completion/Start.lean#L37) |
| 1.1. Порядок и ранние введения | [`Graph.Schedule`](Completion/OrderRule.lean#L13), [`Graph.fixed_prefix`](Completion/OrderRule.lean#L77), [`Graph.AllEarly`](Completion/CountRule.lean#L15), [`Graph.Trace.schedule`](Completion/CountRule.lean#L54), [`Graph.Schedule.balance`](Completion/CountRule.lean#L20), [`Graph.introduction_count`](Completion/CountRule.lean#L62) |
| Теорема A. Оценки для m(k) | [`Compact.refined_lower`](Refined/Estimate.lean#L122), [`Paper.error`](Completion/Bounds.lean#L110), [`Paper.theta`](Completion/Statement.lean#L70), [`Review.bound_A`](ShortBounds.lean#L1194) |
| Теорема B. Изменение на одно ребро | [`Graph.MaxDrop`](Completion/March.lean#L99), [`Paper.prices`](Completion/Statement.lean#L20), [`Compact.V.all_pairs`](Completion/AllPairs.lean#L83), [`Review.edge_bound`](ShortBounds.lean#L118) |
| Теорема C. Ограничение на представителей | [`Graph.Growth.Rigid.near_rainbow`](Refined/Rigidity.lean#L63), [`Paper.rigid_finite`](Completion/Bounds.lean#L72), [`Paper.limit_full`](Completion/Limits.lean#L92) |
| Теорема D. Граф и пара графов | [`Review.upper20`](ShortBounds.lean#L1217), [`Flex.universal`](Completion/FOptimal.lean#L11), [`Flex.barrier`](Completion/FOptimal.lean#L46) |
| 2.1. Граф на девяти вершинах | [`Example.implicit_edge`](Completion/Nine.lean#L53), [`Example.hard`](Completion/Nine.lean#L78), [`Example.easy`](Completion/Nine.lean#L106), [`Example.nine`](Completion/Nine.lean#L123), [`Paper.minimum_three_all`](Completion/Statement.lean#L93) |
| 2.2. Первая конструкция | [`Compact.upper`](EarlyColors/Upper.lean#L95), [`Paper.compact_both`](Completion/Statement.lean#L99) |
| 3.1. Большие вершины | [`Graph.Trap.enough`](EarlyColors/Trap.lean#L79), [`Graph.Trap.isolated`](EarlyColors/Thin.lean#L66) |
| 3.2. Окрестности начальной пары | [`Graph.Hard.starts`](EarlyColors/Strong.lean#L31), [`Graph.high_tied`](EarlyColors/High.lean#L226), [`Graph.Hard.large`](EarlyColors/Strong.lean#L23), [`Graph.Growth.prepare`](Growth/Trace.lean#L118) |
| 3.3. Нижняя оценка порядка | [`Compact.strong_lower`](EarlyColors/Strong.lean#L155) |
| 3.4. Свидетель | [`Graph.Growth.Locked.witness`](Growth/Exchange.lean#L38), [`Graph.Growth.Locked.after`](Growth/Exchange.lean#L75) |
| 3.5. Позднее введение | [`Graph.Growth.Book.suffix`](Growth/Suffix.lean#L51) |
| 3.6. Обмен между парами | [`Graph.Growth.prior`](Refined/Partner.lean#L135), [`Graph.Growth.partner`](Refined/Partner.lean#L64) |
| 3.7. Множество свидетелей | [`Graph.Growth.Book.skip`](Refined/Reduce.lean#L26), [`Graph.Growth.Book.witness_set`](Completion/ExactWitness.lean#L17), [`Graph.Growth.Book.budget`](Refined/Reduce.lean#L73), [`Compact.refined_lower`](Refined/Estimate.lean#L122) |
| 4.1. Представители вне окрестностей | [`Graph.Growth.Rigid.Panel.capacities`](Refined/Capacity.lean#L125) |
| 4.2. Пары разных типов | [`Graph.Growth.Rigid.opposite`](Refined/Pairs.lean#L97), [`Graph.Growth.Rigid.rigid_bound`](Refined/Rigidity.lean#L22), [`Paper.full_at`](Completion/Bounds.lean#L43) |
| § 5. Клика и её предварительная раскраска | [`Graph.Growth.CoreClique.hard_clique`](CoreClique/Main.lean#L80), [`Paper.with_clique`](Completion/Consequences.lean#L46), [`Paper.prescribe`](Completion/Start.lean#L13), [`Paper.precolour`](Completion/Start.lean#L56) |
| 6.1–6.2. Общая палитра | [`Flex.universal`](Completion/FOptimal.lean#L11), [`Flex.Shape`](Completion/FBarrier.lean#L12), [`Flex.resources`](Completion/FBarrier.lean#L55), [`Flex.barrier_arith`](Completion/FOptimal.lean#L19), [`Flex.barrier`](Completion/FOptimal.lean#L46), [`Flex.joint`](Completion/FLimits.lean#L12) |
| 6.3. Уменьшенный граф | [`Trim.attained`](ShortBounds.lean#L1168), [`Trim.improve`](ShortBounds.lean#L1180), [`Review.upper20`](ShortBounds.lean#L1217) |
| Замечание к § 6. Дефицит представителей | [`SplitBound.obstruction`](SplitBound/Result.lean#L58), [`Paper.deficit`](Completion/Consequences.lean#L18), [`Paper.deficit_limit`](Completion/Consequences.lean#L30) |
| 7.1–7.2. Свидетели и цена пары | [`Graph.Growth.investigate`](Completion/PairStartOrder.lean#L25), [`Book.pairCover`](Completion/PairCover.lean#L17), [`Book.weightedBound`](Completion/PairCost.lean#L148), [`Study.lowpair_finite`](Completion/PairLimit.lean#L21), [`pair_liminf`](Completion/PairLimit.lean#L73) |
| 7.3–7.4. Распределение классов | [`Study.concentration`](Completion/Concentration.lean#L33), [`Study.other_side`](Completion/Concentration.lean#L47), [`Study.square`](Completion/Concentration.lean#L67), [`beta_lower`](Completion/SpreadLimit.lean#L86), [`sharp`](Completion/SpreadLimit.lean#L99), [`Study.holes`](Completion/TripleCount.lean#L158), [`Study.extract`](Completion/TripleExtract.lean#L64), [`family_limit`](Completion/TripleLimit.lean#L64) |
| 7.5. Тройки и число исключений | [`Family`](Completion/TripleExtract.lean#L52), [`Family.excess`](Completion/TripleSwap.lean#L29), [`Family.links`](Completion/TripleDeficit.lean#L75), [`Family.deficit`](Completion/TripleDeficit.lean#L49), [`Family.total_errors`](Completion/TripleTotal.lean#L35), [`rigid_triples`](Completion/TripleResult.lean#L15) |
| 7.6–7.7. Направление рёбер и клика | [`edge_direction`](Completion/TripleDirection.lean#L40), [`redirect`](Completion/TripleDirection.lean#L64), [`ReprFor`](Completion/ClipPaint.lean#L15), [`pair_labels`](Completion/ClipColor.lean#L74), [`Family.free_count`](Completion/ClipPaint.lean#L61), [`Family.forced`](Completion/ClipResult.lean#L34), [`forced_clique`](Completion/ClipLimit.lean#L28) |
| 7.8. Клика в окрестности второй вершины | [`Opening.twice`](Completion/HighLink.lean#L69), [`Sheet.orient`](Completion/HighSide.lean#L85), [`Sheet.spent`](Completion/HighCount.lean#L60), [`Sheet.high`](Completion/HighClique.lean#L66), [`TopPairs`](Completion/HighClique.lean#L18), [`GoodDegrees`](Completion/HighDegree.lean#L18), [`high_clique`](Completion/HighResult.lean#L14) |
| 7.9. Объединение клик и четыре ребра | [`TopPairs.before_bound`](Completion/JoinBudget.lean#L33), [`Family.joined`](Completion/JoinFinite.lean#L60), [`Joined`](Completion/JoinFinite.lean#L29), [`FourEdges`](Completion/JoinPattern.lean#L20), [`Joined.pattern`](Completion/JoinPattern.lean#L74), [`Joined.totals`](Completion/JoinTotal.lean#L26), [`joint_clique`](Completion/JoinResult.lean#L16) |
| После 7.9. Общая оценка числа несоседей | [`Escape.conflict`](Completion/JoinEscape.lean#L23), [`TopPairs.shift`](Completion/JoinRotate.lean#L74), [`Joined.merge`](Completion/JoinTotal.lean#L68), [`joint_clique`](Completion/JoinResult.lean#L16) |
| 7.10. Размер и расположение клики | [`Strong.change`](Completion/CoreSwitch.lean#L24), [`Strong.late`](Completion/CoreLate.lean#L42), [`Strong.Stage.clique`](Completion/CoreReserve.lean#L76), [`Strong.build`](Completion/CoreBuild.lean#L22), [`Strong.sides`](Completion/CoreSides.lean#L24), [`Strong.result`](Completion/CoreLimits.lean#L25), [`strong_core`](Completion/CoreResult.lean#L15) |
| § 8. Минимумы и пределы | [`Paper.minimum_three_all`](Completion/Statement.lean#L93), [`Paper.sandwich`](Completion/Statement.lean#L61), [`Flex.gaps`](Completion/FLimits.lean#L56), [`Flex.gap23`](Completion/FLimits.lean#L42), [`Flex.threeStar`](Completion/FLimits.lean#L97), [`Flex.conditional`](Completion/FLimits.lean#L108), [`Flex.limits_m`](Completion/FLimits.lean#L150), [`Flex.limits_original`](Completion/FLimits.lean#L162), [`Flex.limits_M`](Completion/FLimits.lean#L156), [`Review.chain`](ShortBounds.lean#L13), [`Review.three`](ShortBounds.lean#L66), [`Review.gap26`](ShortBounds.lean#L1230) |

### Клики в разделе 8

Теорема [`Graph.Growth.minimum_cliques`](Completion/MinimumCliques.lean#L41) написана непосредственно для графов порядка m(k). Определение [`Graph.Growth.Boundary`](Completion/Boundary.lean#L13) задаёт все четыре числовые последовательности и множества вершин. Предпосылка о сходимости относится к произвольной подпоследовательности. Теорема [`Graph.Growth.clique_boundary`](Completion/MinimumCliques.lean#L26) доказывает тот же вывод без требования минимальности при условии s/√k → 1.

### Связь с обозначениями статьи

В 1.1 список вершин и множество окрашенных вершин на обоих концах отрезка записаны в [`Graph.Schedule`](Completion/OrderRule.lean#L13). Постоянный ранг допускает любое разрешение равенств. В [`Graph.fixed_prefix`](Completion/OrderRule.lean#L77) квантор существования одного инъективного порядка стоит перед квантором по всем продолжениям. В [`Graph.introduction_count`](Completion/CountRule.lean#L62) равенство числа ранних введений величине k − 2 равносильно условию [`Graph.AllEarly`](Completion/CountRule.lean#L15). Оба результата действуют при каждом из двух правил сравнения степеней.

В 3.5 и 3.7 число ещё не использованных цветов на момент выбора первой вершины цвета j равно k − j + 1. Множество из 3.7 имеет в точности |Cᵢ| − 2 вершины. В коде значение s из статьи в этой лемме обозначено буквой e.


Ссылки указывают на места в исходных файлах. В разделе 7 перед короткими именами подразумевается `Graph.Growth.` В обозначении `Strong` собраны леммы о втором обмене. В `Study G f x y S d a` величина `a` соответствует e в статье, сумма d + a соответствует s. Множество `S i` состоит из вершин, окрашенных к первому ходу цвета i. Порядок цветов задаётся появлением в обходе. Арифметика номеров из `Fin k` для этого не используется.

В 7.3 после раскрытия скобок коэффициент при η² равен −2. Неравенство [`Study.square`](Completion/Concentration.lean#L67) сохраняет квадрат, который нужен при переходе к пределу. В 7.4 это даёт liminf B/s ≥ √(2/c² − 1) при 0 < c < √2. При c = 1 получаются B/s → 1 и e/s → 0.

В 7.5 тройки индексируются вершинами w из T. За w закреплено множество пар J(w). В [`rigid_triples`](Completion/TripleResult.lean#L15) число исключений делится на s². При подсчёте сочетаний двух троек учтены оба порядка и даже диагональ. В [`Family.links`](Completion/TripleDeficit.lean#L75) проверены несмежность двух свидетелей и наличие второго ребра у соседа более раннего свидетеля. В 7.7 [`Family.forced`](Completion/ClipResult.lean#L34) ограничивает потерю троек величиной 4(⌊√E⌋ + 1), где E есть сумма обоих счётчиков исключений. Условия конечной оценки заданы в [`Rich`](Completion/TripleDeficit.lean#L35) и в предпосылке на [`radius`](Completion/ClipResult.lean#L26). В [`forced_clique`](Completion/ClipLimit.lean#L28) выполняется переход к пределу.

В 7.8 свойства пар собраны в [`TopPairs`](Completion/HighClique.lean#L18). Первая вершина каждой пары лежит в X, вторая в Y. Вторые вершины образуют клику. В [`high_clique`](Completion/HighResult.lean#L14) граница отклонения степени от k и k + s одна для всех отобранных пар, а её отношение к s стремится к нулю.

Сразу после 7.9 для каждого оставленного представителя число несоседей не превосходит |H′| − |Z|, где Z есть общее множество индексов из 7.9. В Lean этот вывод получается сразу из [`Joined.merge`](Completion/JoinTotal.lean#L68) и двух пределов для мощностей. В 7.9 предикат [`FourEdges`](Completion/JoinPattern.lean#L20) указывает всё множество рёбер между тройками. Исключения учитывает [`patternErrors`](Completion/JoinPattern.lean#L25).

В 7.10 обозначению δ соответствует [`Strong.shortage`](Completion/CoreLate.lean#L40). Использованное в доказательстве неравенство (7) для числа более ранних пар доказано в [`TopPairs.before_bound`](Completion/JoinBudget.lean#L33). Там учитываются все классы с двумя соседями вне выбранных троек, включая пары. После обмена [`Strong.change`](Completion/CoreSwitch.lean#L24) требует правильной раскраски только на графе без удалённой вершины. В [`Strong.Stage.clique`](Completion/CoreReserve.lean#L76) заново проверяется выбор вспомогательного индекса среди более поздних пар. Теорема [`Strong.build`](Completion/CoreBuild.lean#L22) даёт нижнюю границу k − s − 6 − 2(e + 1 + δ). Сходимость δ/s к нулю проверена в [`Strong.result`](Completion/CoreLimits.lean#L25).

В коде [`Paper.m`](Completion/Bounds.lean#L28) относится к исходной степени. Для [`Paper.M₀`](Completion/Statement.lean#L47) нужна пара графов для исходной степени, для [`Paper.M`](Completion/Bounds.lean#L29) одна пара должна подходить при обоих правилах. При k ≥ 338 для m(k) доказана верхняя оценка 2k + ⌊√(8k/3)⌋ + 20, а для M₀(k) и M(k) получена оценка 2k + ⌊√(8k/3)⌋ + 21. Для общих минимумов установлены границы от 1 до √(8/3) на нижний и верхний пределы нормированного избытка. Для ограниченного класса из 6.2 величины [`Flex.ms`](Completion/FMin.lean#L31), [`Flex.ms₀`](Completion/FMin.lean#L32) и [`Flex.ms₂`](Completion/FMin.lean#L33) имеют общий предельный коэффициент √(8/3). Оценка разности числом 23 без дополнительных предположений относится только к этому классу.

### Границы проверки

Протокол подтверждает доказательства формулировок на Lean. Их соответствие математическому тексту можно проверить по ссылкам выше. Несколько утверждений статьи иногда следуют из одного, более сильного, результата. Для некоторых доказательств использовано несколько лемм. Открытые вопросы в конце раздела 8 не приняты в качестве аксиом. Существование общего предела для m(k) и равенство m(k) и M₀(k) для всех достаточно больших k остаются открытыми.
